
import os
import re
import json
import difflib
import functools
import hashlib
import ctypes
import base64
import shutil
import subprocess
import sys
import threading
import time
import socket
import ssl
import traceback
import webbrowser
import urllib.request
import urllib.parse
import urllib.error
from concurrent.futures import ThreadPoolExecutor, as_completed
import datetime
import unicodedata
from collections import Counter
import tkinter as tk
import tkinter.font as tkfont
from tkinter import ttk, messagebox, filedialog

import requests
from google.auth.transport.requests import Request, AuthorizedSession
from google.auth.exceptions import RefreshError
from google.oauth2.credentials import Credentials
from google_auth_oauthlib.flow import InstalledAppFlow
from googleapiclient.discovery import build

# Мини-поиск по Google Таблицам. Окно поверх всех окон.
# Установка: pip install google-api-python-client google-auth-httplib2 google-auth-oauthlib
# Рядом с файлом должен лежать credentials.json (OAuth-клиент типа "Desktop app").
# При первом запуске откроется браузер для входа в Google-аккаунт,
# после этого создастся token.json и вход больше не нужен.
# Запуск: python sheets_search.py

# ---------------- НАСТРОЙКИ ----------------
SPREADSHEETS = {
    "Лента": "1Hd4GsODusS_-Q262-XM5ZD5cWpRrAZadJhpNyYao9HI",
    "Тарифы": "1Q4TPGi73oFjQQ5VT3pn46Xjs3IX51toWMrHQJBn7J1c",
    "Дом Лента": "135pjeW1kQHV1uQxZCpimW-WbRnbB_ELplNYXw-gslwI",
}

# Листы по режимам: (книга, gid). Названия вкладок не важны.
MODES = {
    "Оффлайн": {
        "vacancies": [("Лента", 1579328467)],
        # Таблица1 (ГМ/СМ по уровням) + старые тарифы + РТЗ
        "rates": [
            ("Тарифы", 1074161220),  # Таблица1
            ("Тарифы", 504429508),
            ("Тарифы", 78922896),
            ("Тарифы", 465973705),   # ОКЕЙ: отдельные ставки для юр. лица «ОКЕЙ»
        ],
    },
    "Онлайн": {
        "vacancies": [("Лента", 541221892)],
        "rates": [
            ("Тарифы", 1074161220),  # Лента Оффлайн/Пикеры ЯС (ЧТС "1, 2, 3")
            ("Тарифы", 234150556),   # Тариф за пик ЯС (ЧТС "1, 2, 3")
            ("Тарифы", 801978725),   # Лента пикеры ГМ (оригинал) (ЧТС "1 ур, 2 ур")
            ("Тарифы", 1941662262),  # Лента пикеры СМ (оригинал) (ЧТС "1 ур, 2 ур")
            ("Тарифы", 1048194870),
            ("Тарифы", 1502811058),
        ],
    },
    "Купер": {
        "vacancies": [],
        "rates": [("Тарифы", 1564785051)],
    },
    "Дом Лента": {
        "vacancies": [("Дом Лента", 2001308008)],
        "rates": [("Тарифы", 264740609)],
    },
}

# Услуги Оффлайн (старые тарифы, лист "Лента Цены ОФФЛАЙН(оригинал)").
# В настройках внизу окна можно включать/выключать каждую.
OFFLINE_SERVICES = [
    "Квалифицированные услуги на производстве",
    "Неквалифицированные услуги на производстве",
    "Квалифицированные услуги в столовой",
    "Неквалифицированные услуги в столовой",
    "Услуга по обслуживанию за прилавком",
]

_LV = r"(1[0-5]|[1-9])"                       # уровни в тарифах бывают до 15
_LV_END = r"(?![\d/]|[:.,]\d)"
_LVL_ADJ = r"(?:(?:нов\w*|базов\w*|повышенн\w*|следующ\w*|обычн\w*|ваш\w*|тарифн\w*)\s+){0,2}"
_UR = r"ур(?:\.|ов\w*|(?![а-яё]))"
_RI = re.I
_LVL_PATTERNS = (
    # «4 уровень», «5 новый уровень оплаты», «10ур;», «3-й ур.»
    re.compile(r"(?<![\d.,/:])" + _LV + r"(?!\d)\s*(?:-\s*(?:й|ый|ой|го|му|ому|ым)?)?\s*(?:(?:й|ый|ой|го|му|ому|ым)\s*)?" + _LVL_ADJ + _UR, _RI),
    # «уровень 5», «уровень оплаты: 5», «уровень ЗП "3"»
    re.compile(r"ур(?:\.|ов\w*)\s*(?:оплаты|чтс|тариф\w*|ставк\w*|з/?п|зарплат\w*)?\s*(?:№|n|номер)?\s*[:=\-–—]?\s*[\"«'“]?\s*"
               + _LV + _LV_END, _RI),
    # «ЧТС 5»
    re.compile(r"чтс\s*(?:№|n)?\s*[:=\-–—]?\s*" + _LV + _LV_END, _RI),
    # «5 ЧТС», «5 тариф»
    re.compile(r"(?<![\d.,/:])" + _LV + r"(?!\d)\s*(?:-?\s*(?:й|ый|ой))?\s*(?:чтс|тариф\w*)", _RI),
    # «уровень указан старый (новый 8)», «НОВЫЙ 7 УР», «новый уровень 7»
    re.compile(r"нов\w*\s*(?:ур(?:\.|ов\w*)\s*(?:оплаты\s*)?)?[:=\-–—]?\s*" + _LV + _LV_END, _RI),
)
# «по 5(10) уровню» — старый и новый номер в скобках
_LVL_BRACKET = re.compile(r"(?<![\d.,/:])(\d{1,2})\s*\(\s*(\d{1,2})\s*\)\s*(?:-?\s*(?:й|ый|ой|му|ому))?\s*" + _UR, _RI)
# ставка прямо в рублях: «ЧТС 282 рублей», «5 уровень, 272 р/час», «чтс = 222 р/ч»
_RATE_IN_TEXT = re.compile(r"(?:чтс|ставк\w*|оплат\w*|тариф\w*|будет)[^.;\n]{0,25}?(?<![\d])(\d{3})\s*(?:р\b|руб|₽)", _RI)

_MONTHS = r"(?:январ|феврал|март|апрел|ма[яй]|июн|июл|август|сентябр|октябр|ноябр|декабр)\w*"
_TAG_PATTERNS = (
    ("без опыта", re.compile(r"без\s+опыт\w*|без\s+стаж\w*|новичк\w*|нет\s+опыта", _RI)),
    ("с опытом", re.compile(r"(?<![а-я])с\s+опыт\w*|при\s+опыт\w*|опыт\w*\s+(?:от|более|боле)\w*|со\s+стаж\w*|стаж\w*\s+(?:от|более)", _RI)),
    ("дата", re.compile(
        r"(?<![а-я])со?\s+(?:\d{1,2}[./]\d{1,2}(?:[./]\d{2,4})?|\d{1,2}\s+" + _MONTHS + r"|" + _MONTHS
        + r"|(?:следующ\w+|ближайш\w+|этой|этого|нов\w+)\s+(?:недел|месяц)\w*|\d+\s*(?:недел|месяц)\w*)"
        r"|(?:через|после)\s+(?:\d+\s+)?(?:недел|месяц|испытат|стажир)\w*", _RI)),
    ("после адаптации", re.compile(r"адаптац\w+|испытательн\w+|стажировк\w+|переведен\w*\s+на", _RI)),
    ("новый уровень", re.compile(r"нов\w+\s+ур(?:\.|ов\w*)|по[\s-]нов\w+", _RI)),
    ("ночь", re.compile(r"(?<![а-я])ночь\w*|ночн\w+", _RI)),
    ("СМЗ", re.compile(r"(?<![а-я])смз(?![а-я])|самозанят\w*", _RI)),
)
_GENDER = (("мужчина", re.compile(r"мужчин\w*|(?<![а-я])муж(?:\.|(?![а-я]))|мальчик\w*", _RI)),
           ("женщина", re.compile(r"женщин\w*|(?<![а-я])жен(?:\.|(?![а-я]))|девушк\w*|девочк\w*", _RI)))
_SENT_END = re.compile(r"(?<=[а-яa-z\d])\.\s*(?=[А-ЯA-Z])|[;\n]")


def _cl_prep(text):
    """Текст комментария: без невидимых символов, обычные пробелы, ё→е, регистр сохраняем."""
    t = (text or "").translate(_NORM_TBL).replace("ё", "е").replace("Ё", "Е")
    return t


def _level_tags(seg):
    out = []
    for name, rx in _TAG_PATTERNS:
        m = rx.search(seg)
        if m:
            out.append(m.group(0).strip() if name == "дата" else name)
    return out


def _clip(txt, limit, from_end=False):
    txt = re.sub(r"\s+", " ", txt).strip(" \t,.;:-–—«»\"'")
    txt = re.sub(r"^[)\s]+", "", txt)
    if len(txt) > limit:
        if from_end:
            cut = txt[-limit:]
            sp = cut.find(" ")
            txt = cut[sp + 1:] if sp != -1 else cut
        else:
            cut = txt[:limit]
            sp = cut.rfind(" ")
            txt = (cut[:sp] if sp > 15 else cut) + "…"
    txt = txt.strip(" \t,.;:-–—")
    if txt.count("(") > txt.count(")"):
        txt += ")"
    elif txt.count(")") > txt.count("("):
        txt = txt.rstrip(")").strip()
    return txt


_SUBJ_STOP = re.compile(r"\b(?:оплаты|оплата|оплате|уровень|уровня|ур|ставка|ставки|по|на|в|для|до|только|то|будет|станет|и|с|системе|система|системы|новой|новый|новая)\b", _RI)


def _level_hint(t, st, en, lo_bound, hi_bound, is_new=False):
    """Кому/где/когда относится уровень: «без опыта», «с 15 декабря», «МУЖЧИНА в секцию Овощи и фрукты»."""
    # границы предложения/пункта вокруг найденного уровня
    left = lo_bound
    for m in _SENT_END.finditer(t, lo_bound, st):
        left = m.end()
    m = _SENT_END.search(t, en, hi_bound)
    right = m.start() if m else hi_bound
    before = t[left:st]
    after = t[en:right]
    # «после» обрезаем по « - », «:», «,», «(» — дальше обычно уже описание работы
    after_main = re.split(r"\s[-–—]\s|[:,()]|\.", after, maxsplit=1)[0]
    after_main = _clip(re.sub(r"^\s*(?:оплаты|оплата|уровень|ур\.?|по|на|для|в)\b\s*", "", after_main.strip(), flags=_RI), 48)
    if not _SUBJ_STOP.sub("", after_main).strip(" ,.-"):
        after_main = ""
    before_clip = _clip(re.sub(r"\s(?:на|по|в|для|до|только|то|будет|станет)\s*$", "", before.strip(), flags=_RI), 30, from_end=True)
    if not _SUBJ_STOP.sub("", before_clip).strip(" ,.-"):
        before_clip = ""
    subject = after_main or ("" if is_new else before_clip)
    resid = subject
    for _n, _rx in _TAG_PATTERNS:
        resid = _rx.sub("", resid)
    if not _SUBJ_STOP.sub("", resid).strip(" ,.-"):
        subject = ""
    # условия: сначала в пределах запятых вокруг уровня, потом шире
    lc = max(before.rfind(","), before.rfind(";"))
    rc = after.find(",")
    mid = t[st:en]
    near = before[lc + 1:] + " " + mid + " " + (after[:rc] if rc != -1 else after[:70])
    tags = _level_tags(near) or _level_tags(before[-60:] + " " + mid + " " + after[:70])
    if is_new and "новый уровень" not in tags:
        tags.insert(0, "новый уровень")
    low = subject.lower()
    parts = [x for x in tags if x.lower() not in low]
    for gname, grx in _GENDER:
        if grx.search(after_main) or (not after_main and grx.search(before[-60:])):
            if not grx.search(subject):
                parts.append(gname)
            break
    if subject:
        parts.append(subject)
    return ", ".join(dict.fromkeys(parts))


def comment_level_items(text):
    """Уровни оплаты из комментария работодателя с условиями:
    «без опыта 3 ур, с опытом 4 ур», «7 новый уровень МУЖЧИНА в секцию Овощи» -> [(3, 'без опыта'), ...]"""
    t = _cl_prep(text)
    found = []
    for rx in _LVL_PATTERNS:
        for m in rx.finditer(t):
            found.append([m.start(), m.end(), int(m.group(1)), ""])
    for m in _LVL_BRACKET.finditer(t):
        a_, b_ = int(m.group(1)), int(m.group(2))
        found.append([m.start(), m.end(), a_, f"{a_}({b_})"])
        found.append([m.start(), m.end(), b_, f"{a_}({b_})"])
    found = [f for f in found if 1 <= f[2] <= 15]
    found.sort(key=lambda f: (f[0], f[1]))
    # одинаковый уровень, найденный разными шаблонами на одном месте, считаем один раз
    merged = []
    for f in found:
        for g in merged:
            if g[2] == f[2] and f[0] <= g[1] + 3 and f[1] >= g[0] - 3:
                g[0], g[1] = min(g[0], f[0]), max(g[1], f[1])
                g[3] = g[3] or f[3]
                break
        else:
            merged.append(list(f))
    merged.sort(key=lambda f: (f[0], f[1]))
    out = []
    for i, (st, en, lv, extra) in enumerate(merged):
        # границы: предыдущий и следующий найденный уровень
        lo = max([m_[1] for m_ in merged if m_[1] <= st and m_ is not merged[i]] + [0])
        hi = min([m_[0] for m_ in merged if m_[0] >= en and m_ is not merged[i]] + [len(t)])
        hint = extra or _level_hint(t, st, en, lo, hi, is_new=bool(re.match(r"нов", t[st:en], _RI)))
        item = (lv, hint)
        if item in out:
            continue
        if not hint and any(o[0] == lv for o in out):
            continue
        out = [o for o in out if not (o[0] == lv and not o[1] and hint)]
        out.append(item)
    return out


def comment_levels(text):
    """Только номера уровней (без повторов), в порядке появления."""
    res = []
    for lv, _h in comment_level_items(text):
        if lv not in res:
            res.append(lv)
    return res


_LEVEL_WORDS = (
    re.compile(r"повышени\w+\s+уровн\w*(?:\s+по\s+результат\w*(?:\s+работы)?)?|по\s+результат\w*\s+работы\s+повышени\w+\s+уровн\w*", _RI),
    re.compile(r"повышенн\w+\s+уровен(?:ь|я|ю)", _RI),
    re.compile(r"максимальн\w+\s+уровен(?:ь|я|ю)", _RI),
    re.compile(r"(?<![а-я])ур\.?\s+по\s+смз", _RI),
    re.compile(r"уровень\s+указан\s+по\s+[^.!;\n]{3,30}", _RI),
)


def comment_level_words(text):
    """Упоминания уровня без номера («повышение уровня по результату работы», «ур по СМЗ»)."""
    t = re.sub(r"\s+", " ", _cl_prep(text))
    out = []
    for rx in _LEVEL_WORDS:
        m = rx.search(t)
        if m:
            w = m.group(0).strip()
            w = w[:60].rstrip() + ("…" if len(m.group(0)) > 60 else "")
            if w.lower() not in [x.lower() for x in out]:
                out.append(w)
    return out


def comment_rate_items(text):
    """Ставки, названные в комментарии прямо в рублях: [282, 272]."""
    t = _cl_prep(text)
    res = []
    for m in _RATE_IN_TEXT.finditer(t):
        v = int(m.group(1))
        if 100 <= v <= 999 and v not in res:
            res.append(v)
    return res


# Столбцы первой таблицы: (id, заголовок, поле вакансии, ширина, мин. ширина, вес при растяжении)
VAC_BASE_COLS = [
    ("tk", "ТК", "тк", 60, 40, 0.3), ("addr", "Адрес", "адрес", 230, 90, 4),
    ("city", "Город", "город", 130, 60, 2), ("div", "Дивизион", "дивизион", 110, 60, 1.5),
    ("job", "Должность", "должность", 150, 60, 2), ("chts", "ЧТС", "чтс", 70, 35, 0.4),
    ("graph", "График", "график", 180, 60, 2)]
VAC_EXTRA_COLS = {
    "Оффлайн": [("usl", "Услуга", "услуга", 170, 60, 2), ("age", "Возраст", "возраст", 65, 58, 0.4),
                ("tip", "Тип ТК", "тип_тк", 60, 40, 0.3),
                ("act", "Актуальна?", "статус", 85, 50, 0.6), ("cnt", "Нужно", "колво", 55, 40, 0.3)],
    "Онлайн": [("age", "Возраст", "возраст", 65, 58, 0.4), ("tip", "Тип ТК", "тип_тк", 60, 40, 0.3),
               ("cnt", "Кол-во ресурсов", "колво", 100, 50, 0.6)],
}


COMMENT_FALLBACK = "все вопросы уже сможете задать лично на собеседовании"


def tidy_text(text):
    """Текст поля для показа: переносы любого вида (\\r\\n, пустые строки между строками)
    превращаем в обычные строки подряд, лишние пробелы убираем."""
    lines = [re.sub(r"[ \t\u00a0]+", " ", ln).strip() for ln in re.split(r"[\r\n]+", text or "")]
    return "\n".join(ln for ln in lines if ln)

# По какой таблице считать почасовую ставку услуги (настройка у каждой услуги).
TABLE_AUTO = "Авто (по ЧТС)"
TABLE_ORIG = "Цены оффлайн (оригинал)"
TABLE_YAS = "Оффлайн/Пикеры ЯС"
TABLE_CHOICES = [TABLE_AUTO, TABLE_ORIG, TABLE_YAS]
TABLE_TO_KIND = {TABLE_AUTO: "", TABLE_ORIG: "цены оффлайн", TABLE_YAS: "таблица1"}
OTHER_SVC = "Остальные услуги (не из списка)"

# Каким должностям какие таблицы тарифов разрешены (Онлайн).
# Всё, что не попало в mapping — ставок не показываем вообще.
ONLINE_JOB_TO_RATES = {
    "пикер": ["таблица1", "тариф за пик", "пикеры оригинал"],
    "разнорабоч": ["таблица1", "пикеры оригинал"],   # как пикер, но БЕЗ пика
    "комплект": ["таблица1", "тариф за пик", "пикеры оригинал"],
    "авто": ["авто"],
    "кгт": ["авто"],
    "вело": ["вело"],
}

# Если города вакансии нет в таблицах тарифов — можно указать, по какому
# городу брать ставку. Ключ — город вакансии (строчными), значение — список
# названий из тарифов. Пример (раскомментируйте, если подтверждено):
# CITY_ALIASES = {"ленинградская область": ["санкт-петербург"]}
CITY_ALIASES = {}

# Дом Лента: если ГОРОДА вакансии нет в тарифах, ставка берётся по городу из тарифов
# в зависимости от области в адресе вакансии. Ключ — область (строчными, как в адресе),
# значение — город из тарифов. Не нужно — удалите строку; тогда будет "города нет".
DOM_REGION_TO_CITY = {
    "московская область": "москва",
    "ленинградская область": "санкт-петербург",
}

MAX_RESULTS = 300
# Название программы (заголовок окна и шапка)
APP_NAME = "Точно в срок"
APP_VERSION = "2026.12.16.0332"      # publish.py ставит новую версию при каждой публикации
UPDATE_SHEET = ""      # ID таблицы с обновлениями: publish.py подставляет сам из publish_target.txt
UPDATE_URL = "https://raw.githubusercontent.com/SlivGoChan/TVS/main/sheets_search.py"        # ссылка на обновления (GitHub): publish.py подставляет сам из publish_target.txt
UPDATE_PUBKEY = "-----BEGIN RSA PUBLIC KEY-----\nMIIBCgKCAQEAqFCQO043OKunSKsI2n4Z3NzmvCDec9GVXIKqs/ZUnJvNZk3PU6Gc\nUlOSY21aUOqigLZjSUBZwWXOV+MOA54FjvcwAAyl4Bkh9bUYf4vhY9so5utG1UaU\nsHl0J0UjnIl5XZFmoHjd2Vo4oBZL/MAW/qC83f/sJDJ8ks+/jZqbVyIfdJAcqp/F\nJqJjYcSjejUDlEMAdMll+CCcUhg9yaoSC01xwiBClgRf5XL2i/f/Wsbkx/y53X3b\nD38o1OTkIDZQZPkzVCVWxIptaDG/2aRYOTcdwaBncttaLuKUbE6jWsbbCz17UKCe\nMoPlHqXDuuPgQKg0iF+dMN+0CuQnjEeiKQIDAQAB\n-----END RSA PUBLIC KEY-----"     # открытый ключ проверки подписи: publish.py подставляет сам (без пересборки exe)
# Автообновление: как часто (в секундах) заново читать все Google-таблицы.
AUTO_REFRESH_SEC = 300
WINDOW_SIZE = "640x860+20+20"     # окно «сбоку»: средний размер
# Настройки вида (меняются в «Настройки → Вид»): множитель шрифта и отступов кнопок.
UI = {"font": 0.9, "pad": 0.55}
PAD_CHOICES = {"Компактные": 0.55, "Обычные": 1.0, "Крупные": 1.3}
# Расстояние между строками «Ключевых полей» (пикселей при масштабе 100%)
KEYGAP_CHOICES = {"Плотно": 0, "Компактно": 1, "Обычно": 3, "Свободно": 5}
FONT_CHOICES = [70, 80, 90, 100, 110, 120, 130]
WIN_PRESETS = {"Маленькое (520×700)": (520, 700), "Среднее (640×860)": (640, 860),
               "Большое (780×1000)": (780, 1000)}
BASE_W, BASE_H = 640, 860         # при таком размере шрифт 100%, дальше масштабируется
TREE_ROW = 32                     # высота строки списков при масштабе 100%
# Папка программы: рядом с .exe (если собрано PyInstaller) или рядом со скриптом.
# Предпочитаем IPv4: в части сетей IPv6-маршрут «висит», и каждое соединение ждёт таймаут.
_orig_getaddrinfo = socket.getaddrinfo


# Настройки сети (прокси) и список адресов Google, которые реально отвечают.
NET = {"effective": ""}
_GOOD_IPS = {}          # хост -> [ip, ...] от быстрого к медленному
_LAST_PROBE = 0.0


# Свой адрес вместо DNS (аналог строки в файле hosts, но только внутри программы):
# хост -> (ip, порт). Имя хоста для TLS-сертификата и заголовка Host остаётся прежним.
HOST_OVERRIDES = {}
OVERRIDE_HOSTS = ("sheets.googleapis.com", "oauth2.googleapis.com")


def parse_override(text):
    # "1.2.3.4" или "1.2.3.4:8443" -> (ip, port); пусто -> None; ошибка -> ValueError
    t = (text or "").strip()
    if not t:
        return None
    t = re.sub(r"(?i)^https?://", "", t).rstrip("/")
    ip, _, port = t.partition(":")
    parts = ip.split(".")
    if len(parts) != 4 or not all(x.isdigit() and 0 <= int(x) <= 255 for x in parts):
        raise ValueError("нужен IPv4-адрес вида 142.250.74.10 или 142.250.74.10:443")
    port = int(port) if port else 443
    if not 1 <= port <= 65535:
        raise ValueError("порт должен быть от 1 до 65535")
    return ip, port


def _ipv4_first(*args, **kwargs):
    host_ = args[0] if args else kwargs.get("host")
    ov = HOST_OVERRIDES.get(host_) if isinstance(host_, str) else None
    if ov:
        ip_, port_ = ov
        return [(socket.AF_INET, socket.SOCK_STREAM, 6, "", (ip_, port_))]
    res = _orig_getaddrinfo(*args, **kwargs)
    res = sorted(res, key=lambda r: 0 if r[0] == socket.AF_INET else 1)
    host = args[0] if args else kwargs.get("host")
    good = _GOOD_IPS.get(host)
    if good:
        rank = {ip: i for i, ip in enumerate(good)}
        res = sorted(res, key=lambda r: rank.get(r[4][0], 10_000))
    return res


socket.getaddrinfo = _ipv4_first

APP_DIR = (os.path.dirname(sys.executable) if getattr(sys, "frozen", False)
           else os.path.dirname(os.path.abspath(__file__)))
CONFIG_FILE = os.path.join(APP_DIR, "sheets_search_cfg.json")
# -------------------------------------------

SCOPES = ["https://www.googleapis.com/auth/spreadsheets.readonly"]
BASE = APP_DIR
CREDS_FILE = os.path.join(BASE, "credentials.json")
TOKEN_FILE = os.path.join(BASE, "token.json")

LOG_FILE = os.path.join(BASE, "sheets_search.log")
# Кэш базы на диске: программа открывается сразу, свежие данные подгружаются фоном.
CACHE_FILE = os.path.join(BASE, "sheets_search_cache.json")
CACHE_VERSION = 1

# Тип тарифной таблицы: по gid (точно) или по названию вкладки (запасной вариант).
RATE_KIND_BY_GID = {
    1074161220: "таблица1",        # Лента Оффлайн/Пикеры ЯС — почасовая, ЧТС "1, 2, 3"
    504429508:  "цены оффлайн",    # Лента Цены ОФФЛАЙН(оригинал) — почасовая, ЧТС "1 ур, 2 ур"
    78922896:   "ртз",
    465973705:  "окей",           # ОКЕЙ — города × услуги × тариф 1–5 уровня
    234150556:  "тариф за пик",    # Тариф за пик ЯС — ставка за пик
    801978725:  "пикеры оригинал", # Лента пикеры ГМ (оригинал): штучка + почасовая по ЧТС
    1941662262: "пикеры оригинал", # Лента пикеры СМ (оригинал)
    1048194870: "авто",            # Авто курьеры ЯС СМЗ
    1502811058: "вело",            # Вело лента
    1564785051: "купер",           # Купер тариф
    264740609:  "дом-лента тариф",
}


def rate_kind(r):
    k = RATE_KIND_BY_GID.get(r.get("gid"))
    if k:
        return k
    sheet_l = norm(r.get("sheet", ""))
    for key in RATE_KIND_BY_GID.values():
        if key in sheet_l:
            return key
    return ""


def log(msg, exc=False):
    """Пишет строку в sheets_search.log и в консоль. exc=True — с трейсбеком."""
    line = f"[{datetime.datetime.now().strftime('%d.%m.%Y %H:%M:%S')}] {msg}"
    if exc:
        line += "\n" + traceback.format_exc()
    try:
        print(line)
    except Exception:
        pass
    try:
        if os.path.exists(LOG_FILE) and os.path.getsize(LOG_FILE) > 2_000_000:
            os.replace(LOG_FILE, LOG_FILE + ".old")
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception:
        pass


# ---------------- ТЕМЫ ----------------
FONT = "Segoe UI"
JOB_DIVIDER = "— нет по этому адресу —"

# Именованные шрифты: меняем размер в одном месте — перекрашивается весь интерфейс.
FONT_SPECS = {
    "App": (10, "normal"), "AppSmall": (9, "normal"), "AppBold": (10, "bold"),
    "AppHead": (9, "bold"), "AppTree": (11, "normal"), "AppKey": (11, "normal"),
    "AppKeyBold": (12, "bold"), "AppBrand": (15, "bold"), "AppSearch": (13, "normal"),
}


def ensure_fonts(root):
    for name, (size, weight) in FONT_SPECS.items():
        try:
            tkfont.nametofont(name)
        except tk.TclError:
            tkfont.Font(root=root, name=name, family=FONT, size=size, weight=weight)


def scale_fonts(scale):
    for name, (size, _w) in FONT_SPECS.items():
        try:
            tkfont.nametofont(name).configure(size=max(6, round(size * scale)))
        except tk.TclError:
            pass

THEMES = {
    "Светлая": {
        "bg": "#f4f5f9", "fg": "#1c2030", "field": "#ffffff", "muted": "#6a7185",
        "head": "#eceef6", "sel": "#e3e8ff", "sel_fg": "#1c2030",
        "border": "#dcdfeb", "btn": "#e9ebf4",
        "accent": "#4f5bd5", "accent_fg": "#ffffff", "accent_hover": "#434ec0",
        "ok": "#15803d", "err": "#c62828", "okey": "#c026d3",
    },
    "Тёмная": {
        "bg": "#14161c", "fg": "#e7e9f0", "field": "#1d2028", "muted": "#8a91a4",
        "head": "#252934", "sel": "#31397a", "sel_fg": "#ffffff",
        "border": "#2c303c", "btn": "#272b36",
        "accent": "#7b86ff", "accent_fg": "#10121a", "accent_hover": "#98a1ff",
        "ok": "#4ade80", "err": "#ff7b7b", "okey": "#ff7ad9",
    },
}


def apply_theme(root, name):
    # Перекрашивает всё окно. База — clam: цвета работают в обеих темах.
    t = THEMES.get(name, THEMES["Тёмная"])
    ensure_fonts(root)
    style = ttk.Style(root)
    style.theme_use("clam")
    root.configure(bg=t["bg"])
    root.option_add("*TCombobox*Listbox.background", t["field"])
    root.option_add("*TCombobox*Listbox.foreground", t["fg"])
    root.option_add("*TCombobox*Listbox.selectBackground", t["sel"])
    root.option_add("*TCombobox*Listbox.selectForeground", t["sel_fg"])
    root.option_add("*TCombobox*Listbox.font", "App")

    style.configure(".", font="App")
    style.configure("TLabel", background=t["bg"], foreground=t["fg"])
    style.configure("Muted.TLabel", foreground=t["muted"])
    style.configure("Section.TLabel", font="AppBold")
    style.configure("Key.TLabel", font="AppKey")
    style.configure("KeyBold.TLabel", font="AppKeyBold")
    style.configure("KeyWarn.TLabel", font="AppKeyBold", foreground="#ffb347")
    style.configure("KeyOkey.TLabel", font="AppKeyBold", foreground=t["okey"])
    style.configure("KeyMuted.TLabel", font="AppKey", foreground=t["muted"])
    style.configure("KeyOkeyTitle.TLabel", font="AppBold", foreground=t["okey"])
    style.configure("KeyTitle.TLabel", font="App", foreground=t["muted"])
    style.configure("Hint.TLabel", font="App", background=t["field"], foreground=t["muted"])
    style.configure("Brand.TLabel", font="AppBrand", foreground=t["accent"])
    style.configure("Link.TLabel", font="AppHead", foreground=t["muted"])
    style.configure("TFrame", background=t["bg"])

    # мигающая палочка (каретка): белая на тёмной теме, тёмная на светлой — всегда заметная
    try:
        bgc = root.winfo_rgb(t["field"])
        dark_bg = (0.299 * bgc[0] + 0.587 * bgc[1] + 0.114 * bgc[2]) / 257 < 140
    except tk.TclError:
        dark_bg = True
    caret = "#ffffff" if dark_bg else "#000000"
    style.configure("TEntry", fieldbackground=t["field"], foreground=t["fg"],
                    insertcolor=caret, insertwidth=2, bordercolor=t["border"],
                    lightcolor=t["border"], darkcolor=t["border"], padding=6)
    style.map("TEntry", bordercolor=[("focus", t["accent"])],
              lightcolor=[("focus", t["accent"])],
              darkcolor=[("focus", t["accent"])])

    style.configure("TButton", background=t["btn"], foreground=t["fg"],
                    bordercolor=t["btn"], lightcolor=t["btn"], darkcolor=t["btn"],
                    padding=(10, 6), relief="flat", focuscolor=t["btn"])
    style.map("TButton",
              background=[("disabled", t["btn"]), ("pressed", t["sel"]), ("active", t["sel"])],
              foreground=[("disabled", t["muted"]), ("pressed", t["sel_fg"]), ("active", t["sel_fg"])],
              bordercolor=[("pressed", t["sel"]), ("active", t["sel"])],
              lightcolor=[("pressed", t["sel"]), ("active", t["sel"])],
              darkcolor=[("pressed", t["sel"]), ("active", t["sel"])])

    # главная (акцентная) кнопка
    style.configure("Accent.TButton", background=t["accent"], foreground=t["accent_fg"],
                    bordercolor=t["accent"], lightcolor=t["accent"], darkcolor=t["accent"],
                    focuscolor=t["accent"], font="AppBold", padding=(10, 4))
    style.map("Accent.TButton",
              background=[("disabled", t["btn"]), ("pressed", t["accent_hover"]), ("active", t["accent_hover"])],
              foreground=[("disabled", t["muted"]), ("pressed", t["accent_fg"]), ("active", t["accent_fg"])],
              bordercolor=[("disabled", t["btn"]), ("active", t["accent_hover"])],
              lightcolor=[("disabled", t["btn"]), ("active", t["accent_hover"])],
              darkcolor=[("disabled", t["btn"]), ("active", t["accent_hover"])])

    # переключатель режимов в виде «таблеток»
    style.configure("Mode.Toolbutton", background=t["btn"], foreground=t["fg"],
                    bordercolor=t["btn"], lightcolor=t["btn"], darkcolor=t["btn"],
                    padding=(10, 4), relief="flat", focuscolor=t["btn"])
    style.map("Mode.Toolbutton",
              background=[("selected", t["accent"]), ("active", t["sel"])],
              foreground=[("selected", t["accent_fg"]), ("active", t["sel_fg"])],
              bordercolor=[("selected", t["accent"]), ("active", t["sel"])],
              lightcolor=[("selected", t["accent"]), ("active", t["sel"])],
              darkcolor=[("selected", t["accent"]), ("active", t["sel"])])

    style.configure("Small.TButton", padding=(8, 3))
    style.configure("TPanedwindow", background=t["bg"])
    style.configure("Sash", sashthickness=7, gripcount=0, background=t["border"])
    style.configure("TCheckbutton", background=t["bg"], foreground=t["fg"])
    style.map("TCheckbutton",
              background=[("active", t["bg"]), ("pressed", t["bg"])])
    style.configure("TRadiobutton", background=t["bg"], foreground=t["fg"])
    style.map("TRadiobutton",
              background=[("active", t["bg"]), ("pressed", t["bg"])])
    style.configure("TCombobox", fieldbackground=t["field"], foreground=t["fg"],
                    insertcolor=caret, insertwidth=2,
                    background=t["btn"], arrowcolor=t["muted"],
                    bordercolor=t["border"], lightcolor=t["field"],
                    darkcolor=t["field"], padding=5)
    style.map("TCombobox",
              fieldbackground=[("readonly", t["field"])],
              foreground=[("readonly", t["fg"])],
              bordercolor=[("focus", t["accent"])])
    style.configure("TScrollbar", background=t["btn"], troughcolor=t["bg"],
                    bordercolor=t["bg"], lightcolor=t["btn"], darkcolor=t["btn"],
                    arrowcolor=t["muted"], relief="flat")

    style.configure("Treeview", background=t["field"], fieldbackground=t["field"],
                    foreground=t["fg"], bordercolor=t["border"],
                    lightcolor=t["field"], darkcolor=t["field"],
                    rowheight=TREE_ROW, borderwidth=1, font="AppTree")
    style.configure("Treeview.Heading", background=t["head"], foreground=t["muted"],
                    bordercolor=t["head"], lightcolor=t["head"], darkcolor=t["head"],
                    relief="flat", padding=(8, 5), font="AppHead")
    style.map("Treeview.Heading", background=[("active", t["head"])])
    style.map("Treeview",
              background=[("selected", t["sel"])],
              foreground=[("selected", t["sel_fg"])])
    style.configure("TLabelframe", background=t["bg"], foreground=t["fg"],
                    bordercolor=t["border"], lightcolor=t["bg"],
                    darkcolor=t["bg"])
    style.configure("TLabelframe.Label", background=t["bg"], foreground=t["fg"])
    style.configure("TSeparator", background=t["border"])

    # плашка состояния базы (загрузка / актуально / ошибка)
    style.configure("Banner.TFrame", background=t["field"], bordercolor=t["border"],
                    lightcolor=t["border"], darkcolor=t["border"],
                    borderwidth=1, relief="solid")
    for nm, col in (("Busy", t["accent"]), ("Ok", t["ok"]),
                    ("Err", t["err"]), ("Muted", t["muted"])):
        style.configure(f"Banner{nm}.TLabel", background=t["field"], foreground=col,
                        font="AppBold" if nm != "Muted" else "AppSmall")
    style.configure("Banner.Horizontal.TProgressbar", troughcolor=t["head"],
                    background=t["accent"], bordercolor=t["head"],
                    lightcolor=t["accent"], darkcolor=t["accent"], thickness=4)

    # размер кнопок и полей — по настройке «Вид»
    def P(a, b):
        return (max(2, round(a * UI["pad"])), max(1, round(b * UI["pad"])))
    style.configure("TButton", padding=P(10, 6))
    style.configure("Accent.TButton", padding=P(10, 4))
    style.configure("Mode.Toolbutton", padding=P(10, 4))
    style.configure("Small.TButton", padding=P(8, 3))
    style.configure("TEntry", padding=max(2, round(6 * UI["pad"])))
    style.configure("TCombobox", padding=max(2, round(5 * UI["pad"])))
    style.configure("Treeview.Heading", padding=P(8, 5))
    return t


_NORM_TBL = {ord(c): None for c in "\u200b\u200c\u200d\u2060\ufeff\u00ad"}
_NORM_TBL.update({0xA0: " ", 0x2009: " ", 0x202F: " ", 0x2007: " ", 0x2002: " ", 0x2003: " "})


def norm(s: str) -> str:
    # невидимые символы (нулевой пробел и т.п.) и неразрывные пробелы из Авито/Google не мешают
    return s.lower().replace("ё", "е").translate(_NORM_TBL)


# латинские буквы-двойники, которые иногда попадают в текст при копировании
_HOMO = str.maketrans({"a": "а", "c": "с", "e": "е", "o": "о", "p": "р", "x": "х", "y": "у",
                       "k": "к", "m": "м", "t": "т", "h": "н", "b": "в",
                       "A": "А", "C": "С", "E": "Е", "O": "О", "P": "Р", "X": "Х", "Y": "У",
                       "K": "К", "M": "М", "T": "Т", "H": "Н", "B": "В"})
_PUNCT_FIX = {ord("，"): ",", ord("、"): ",", ord("‐"): "-", ord("‑"): "-", ord("–"): "-",
              ord("—"): "-", ord("−"): "-", ord("’"): "'", ord("․"): "."}


_LETTER_RUN = re.compile(r"[A-Za-zА-Яа-яЁё]+")


def fold_homoglyphs(s):
    """Латинские буквы-двойники (a c e o p x y k m t h b) -> русские: внутри слов с кириллицей
    («Cентября» с латинской C) и в номерах домов («35a», «12k»). Одинаково применяется к запросу и к тексту
    базы, поэтому адрес находится, как бы он ни был набран (раньше двойники чинились только в запросе,
    а в базе оставались — и скопированный адрес не находился)."""
    def fix(m):
        w = m.group(0)
        if re.search(r"[А-Яа-яЁё]", w):
            return w.translate(_HOMO)
        st = m.start()
        if len(w) <= 2 and st > 0 and s[st - 1].isdigit():
            return w.translate(_HOMO)
        return w
    return _LETTER_RUN.sub(fix, s)


def clean_query(s, lower=True):
    """Текст запроса без невидимых символов, с обычными пробелами и кириллицей вместо
    латинских двойников. Адрес, скопированный с Авито, часто содержит такие «сюрпризы»."""
    s = unicodedata.normalize("NFC", s or "")
    out = []
    for ch in s:
        cat = unicodedata.category(ch)
        if ch.isspace() or cat in ("Zs", "Zl", "Zp"):
            out.append(" ")
        elif cat in ("Cf", "Cc"):
            continue
        else:
            out.append(ch)
    s = fold_homoglyphs("".join(out).translate(_PUNCT_FIX))
    s = re.sub(r"\s+", " ", s).strip()
    return s.lower().replace("ё", "е") if lower else s


_EN2RU = str.maketrans("qwertyuiop[]asdfghjkl;'zxcvbnm,.`", "йцукенгшщзхъфывапролджэячсмитьбюё")


def swap_layout(text):
    """Запрос набран в английской раскладке («ktybyf 5» вместо «ленина 5») -> по-русски.
    Меняем только слова, где нет кириллицы и есть хотя бы 3 латинские буквы; иначе None."""
    out, changed = [], False
    for tok in (text or "").split():
        letters = re.findall(r"[a-z]", tok.lower())
        if len(letters) >= 3 and not re.search(r"[а-яё]", tok.lower()):
            core = tok.lower()
            tail = ""
            while core and core[-1] in ".,;'":      # точка или запятая в конце — это знак, а не «ю»/«б»
                tail = core[-1] + tail
                core = core[:-1]
            out.append(core.translate(_EN2RU) + tail)
            changed = True
        else:
            out.append(tok)
    return " ".join(out) if changed else None


def _ratio(a, b, cut=0.7):
    sm = difflib.SequenceMatcher(None, a, b)
    if sm.real_quick_ratio() < cut or sm.quick_ratio() < cut:      # дешёвые проверки отсекают почти все слова
        return 0.0
    return sm.ratio()


def fix_typos(words, vocab):
    """Исправляет опечатки в словах запроса по словарю слов из базы (улицы, города, должности).
    Берём только слова от 4 букв, которых в базе нет даже как начала слова; числа не трогаем.
    -> (новые слова, [(было, стало)]) или (None, [])."""
    out, changes = [], []
    for w in words:
        if len(w) < 4 or not re.fullmatch(r"[а-я]+", w) or w in vocab or any(v.startswith(w) for v in vocab):
            out.append(w)
            continue
        best, best_r = None, 0.0
        for v in vocab:
            if abs(len(v) - len(w)) > 2 and len(v) < len(w) + 3:
                continue
            if not (v[0] == w[0] or v[1:3] == w[1:3]):
                continue
            if len(v) > len(w) + 2:                  # напечатали начало слова с опечаткой («ленен» -> «ленин…»)
                r, cand = _ratio(w, v[:len(w)]), v[:len(w)]
                r -= 0.04                            # полное слово предпочитаем обрезку
            else:
                r, cand = _ratio(w, v), v
            if r > best_r:
                best, best_r = cand, r
        if best and best_r >= 0.78:
            out.append(best)
            changes.append((w, best))
        else:
            out.append(w)
    return (out, changes) if changes else (None, [])


def job_filter_match(job_f, job_n, names_n):
    """Фильтр «Должность». Выбрана конкретная должность («повар») — берём её и её варианты
    («повар-универсал», «повар в столовую»), но не «помощник повара». Напечатано начало —
    ищем по началу слов."""
    if not job_f or job_n == job_f:
        return True
    if job_f in names_n:
        return bool(re.match(re.escape(job_f) + r"(?![a-zа-я\d])", job_n))
    if any(n.startswith(job_f) for n in names_n):
        return job_n.startswith(job_f)        # печатают начало названия («пекар» → «Пекарь», не «Помощник пекаря»)
    return any(w.startswith(job_f) for w in re.split(r"[\s/,()\-]+", job_n))   # начало слова внутри названия


def age_bucket(text):
    """Возраст вакансии для фильтра: «16+» (берут несовершеннолетних) или «18+» (всё остальное:
    18+, 18-50, старше 18, 20+, 25+). Пусто или мусор в ячейке -> None."""
    n = age_min(text)
    if n is None or not (12 <= n <= 70):
        return None
    return "16+" if n < 18 else "18+"


def age_min(text):
    """Минимальный возраст из «18+», «от 16 лет», «16-45» -> число; пусто/не указано -> None."""
    m = re.search(r"\d{1,2}", text or "")
    return int(m.group(0)) if m else None


def norm_svc(s: str) -> str:
    # Нормализация названия услуги: регистр, ё, пунктуация, пробелы.
    s = norm(s or "").replace("_", " ")
    s = re.sub(r"[^\w\s]", " ", s)
    return re.sub(r"\s+", " ", s).strip()


def svc_score(a: str, b: str) -> int:
    """Насколько совпадают две услуги: 3 — точно, 2 — одна внутри другой
    (по границам слов), 1 — почти (общие основы слов), 0 — не совпали.
    Границы слов важны: 'квалифицированные...' НЕ входит в 'неквалифицированные...'."""
    a, b = norm_svc(a), norm_svc(b)
    if not a or not b:
        return 0
    if a == b:
        return 3
    pa, pb = " " + a + " ", " " + b + " "
    if pa in pb or pb in pa:
        return 2

    # отрицание 'без' меняет смысл услуги ('без применения' ≠ 'с применением')
    if ("без" in a.split()) != ("без" in b.split()):
        return 0

    def stems(t):
        return {w[:5] for w in t.split() if len(w) > 2}
    sa, sb = stems(a), stems(b)
    common = sa & sb
    if len(common) >= 2 and sa and sb and len(common) / min(len(sa), len(sb)) >= 0.8:
        return 1
    return 0


_REGION_PART = re.compile(
    r"област(?:ь|и)(?!\w)|(?<!\w)обл\.?(?!\w)|(?<!\w)край(?!\w)|республика(?!\w)|"
    r"(?<!\w)респ\.(?!\w)|(?<!\w)округ(?!\w)|автономн\w*\s+округ")
_DISTRICT_PART = re.compile(r"район(?!\w)|(?<!\w)р-н(?!\w)")


def short_address(addr, city=""):
    """Адрес для таблицы: без индекса, страны, области, города и района — остаётся улица и дом.
    Полный адрес виден в «Ключевых полях» и копируется кнопкой «Адрес»."""
    parts = [x.strip() for x in (addr or "").split(",") if x.strip()]
    city_n = norm(city or "").strip()
    keep = []
    for p in parts:
        p = re.sub(r"^\d{6}\s+", "", p)          # индекс, слепленный с городом
        pn = norm(p)
        if re.fullmatch(r"\d{6}", pn) or pn in ("рф", "россия", "российская федерация"):
            continue
        if _REGION_PART.search(pn) or _DISTRICT_PART.search(pn):
            continue
        if city_n and re.sub(r"^(г\.?|город)\s*", "", pn).strip() == city_n:
            continue
        keep.append(p)
    return ", ".join(keep) if keep else (addr or "")


@functools.lru_cache(maxsize=4096)
def fix_typos(text):
    """Исправляет частые опечатки в вакансиях («припавок» -> «прилавком»), чтобы услуга и
    должность распознавались. Работает по похожести слова (>= 80%) на «прилавок»."""
    def fx(m):
        w = m.group(0)
        if len(w) >= 6 and w != "прилавком":
            for tgt in ("прилавок", "прилавком"):
                if difflib.SequenceMatcher(None, w, tgt).ratio() >= 0.8:
                    return "прилавком"
        return w
    return re.sub(r"[а-яё]+", fx, (text or "").lower())


@functools.lru_cache(maxsize=4096)
def match_offline_service(text):
    """Название услуги вакансии -> каноническое имя из OFFLINE_SERVICES ('' если не определить).
    В вакансиях услуги пишут по-разному («Услуга продавца за прилавком»), а в тарифах и
    настройках — «Услуга по обслуживанию за прилавком»: сопоставляем по смыслу."""
    t = fix_typos((text or "").strip())
    if not t:
        return ""
    best, best_sc = "", 0
    for name in OFFLINE_SERVICES:
        sc = svc_score(t, name)
        if sc > best_sc:
            best, best_sc = name, sc
    if best_sc >= 2:
        return best
    n = norm_svc(t)
    if "универсал" in n:
        return ""
    if "прилавк" in n:
        return next((x for x in OFFLINE_SERVICES if "прилавк" in norm(x)), "")
    for key, place in (("столов", "в столовой"), ("производств", "на производстве")):
        if key in n:
            q = "Неквалифицированные" if "неквалиф" in n else (
                "Квалифицированные" if "квалиф" in n else "")
            return f"{q} услуги {place}" if q else ""
    return ""


# Строка спец-тарифа: слово «спец», но не «специальной/спец. техники» из названия услуги.
OKEY_GID = 465973705
# Услуга вакансии «Универсальная услуга (РТЗ + кассир)» в таблицах тарифов называется так:
UNIVERSAL_TARIFF_SERVICE = "Услуги по разработке планограмм и проверке ценников"


SPEC_RE = re.compile(r"спец(?!иальн|\.?\s*техн)")


def city_in_text(city: str, text: str) -> bool:
    # Город как отдельное слово/словосочетание ('омск' НЕ найдётся в 'томск').
    if not city or not text:
        return False
    return re.search(r"(?<!\w)" + re.escape(city) + r"(?!\w)", text) is not None


def clean_rate(v):
    # Ставка — только число: 'ГМ 1 250,5 ₽' -> '1250,5'.
    v = (v or "").replace("\u00a0", " ").strip()
    m = re.search(r"\d[\d ]*(?:[.,]\d+)?", v)
    return m.group(0).replace(" ", "") if m else ""


def numcell(s):
    s = (s or "").strip().replace("\u00a0", "").replace(" ", "")
    return s if re.fullmatch(r"[0-9]+([.,][0-9]+)?", s) else ""


def col_letter(i: int) -> str:
    s = ""
    i += 1
    while i:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


_CREDS = None
_tls = threading.local()


class _FastRequest(Request):
    # обычный Request ждёт ответ до 120 с; при «мёртвом» адресе это минуты
    def __call__(self, url, method="GET", body=None, headers=None, timeout=20, **kwargs):
        return super().__call__(url, method=method, body=body, headers=headers,
                                timeout=timeout, **kwargs)


# ---------------- защита входа Google: токен привязан к компьютеру и пользователю Windows ----------------
_DPAPI_ENTROPY = b"TochnoVSrok/token/v2"


def machine_fingerprint():
    """Отпечаток устройства: MachineGuid Windows + имя пользователя + имя компьютера."""
    parts = []
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Cryptography", 0,
                            winreg.KEY_READ | winreg.KEY_WOW64_64KEY) as k_:
            parts.append(str(winreg.QueryValueEx(k_, "MachineGuid")[0]))
    except Exception:
        pass
    parts += [os.environ.get("USERNAME") or os.environ.get("USER") or "", os.environ.get("COMPUTERNAME") or ""]
    return hashlib.sha256("|".join(parts).encode("utf-8")).hexdigest()


class _DataBlob(ctypes.Structure):
    _fields_ = [("cbData", ctypes.c_uint32), ("pbData", ctypes.POINTER(ctypes.c_char))]


def _dpapi(data, protect):
    """Шифрование Windows DPAPI: расшифровать можно только на этом компьютере под этим пользователем."""
    if os.name != "nt":
        raise OSError("DPAPI доступен только в Windows")
    buf = ctypes.create_string_buffer(data, len(data))
    b_in = _DataBlob(len(data), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char)))
    ebuf = ctypes.create_string_buffer(_DPAPI_ENTROPY, len(_DPAPI_ENTROPY))
    b_ent = _DataBlob(len(_DPAPI_ENTROPY), ctypes.cast(ebuf, ctypes.POINTER(ctypes.c_char)))
    b_out = _DataBlob()
    fn = ctypes.windll.crypt32.CryptProtectData if protect else ctypes.windll.crypt32.CryptUnprotectData
    if not fn(ctypes.byref(b_in), None, ctypes.byref(b_ent), None, None, 1, ctypes.byref(b_out)):   # 1 = без окон
        raise OSError("DPAPI: не удалось " + ("зашифровать" if protect else "расшифровать"))
    try:
        return ctypes.string_at(b_out.pbData, b_out.cbData)
    finally:
        ctypes.windll.kernel32.LocalFree(b_out.pbData)


def token_pack(token_json):
    plain = json.dumps({"fp": machine_fingerprint(), "token": json.loads(token_json),
                        "ts": int(time.time())}).encode("utf-8")
    return json.dumps({"v": 2, "enc": base64.b64encode(_dpapi(plain, True)).decode("ascii")})


def token_unpack(text):
    """-> (словарь токена, "") или (None, причина). Старый открытый token.json не принимается."""
    try:
        d = json.loads(text)
    except ValueError:
        return None, "файл повреждён"
    if not isinstance(d, dict) or d.get("v") != 2 or not d.get("enc"):
        return None, "токен в старом, незащищённом формате"
    try:
        plain = _dpapi(base64.b64decode(d["enc"]), False)
    except Exception:
        return None, "токен создан на другом компьютере или под другим пользователем Windows"
    try:
        obj = json.loads(plain.decode("utf-8"))
    except ValueError:
        return None, "токен повреждён"
    if obj.get("fp") != machine_fingerprint():
        return None, "изменилось устройство"
    tok = obj.get("token")
    return (tok, "") if isinstance(tok, dict) else (None, "токен повреждён")


def _drop_token():
    try:
        if os.path.exists(TOKEN_FILE):
            os.remove(TOKEN_FILE)
    except OSError:
        pass


def _save_token(creds):
    try:
        packed = token_pack(creds.to_json())
        with open(TOKEN_FILE, "w", encoding="utf-8") as f:
            f.write(packed)
    except Exception:
        log("Не удалось сохранить token.json (вход придётся повторить при следующем запуске)", exc=True)


def get_service():
    global _CREDS
    creds = None
    if os.path.exists(TOKEN_FILE):
        try:
            with open(TOKEN_FILE, encoding="utf-8") as f_:
                info_, why_ = token_unpack(f_.read())
            if info_ is None:
                log(f"Вход Google не принят ({why_}) — нужен новый вход в Google")
                _drop_token()
            else:
                creds = Credentials.from_authorized_user_info(info_, SCOPES)
        except Exception:
            log("token.json не читается — нужен новый вход в Google", exc=True)
            _drop_token()
            creds = None
    if creds and not creds.valid and creds.refresh_token:
        # Обновляем вход. Если проблема в СЕТИ — токен не трогаем и браузер не открываем
        # (раньше любая ошибка сети приводила к новому входу в Google при каждом запуске).
        net_err = None
        for attempt in range(1, 4):
            try:
                creds.refresh(_FastRequest())
                net_err = None
                break
            except RefreshError as e:
                if getattr(e, "retryable", False):
                    net_err = e
                    log(f"Обновление входа: временная ошибка ({attempt}/3): {e}")
                    time.sleep(1.5)
                    continue
                log(f"Вход Google больше не действителен ({e}) — нужен новый вход")
                creds = None
                net_err = None
                break
            except Exception as e:
                net_err = e
                log(f"Обновление входа: попытка {attempt}/3 не удалась: "
                    f"{type(e).__name__}: {e}")
                time.sleep(1.5)
        if net_err is not None:
            raise ConnectionError(
                "Нет связи с Google при обновлении входа. Нажмите «Сеть» и "
                f"подключите прокси ({type(net_err).__name__})")
        if creds is not None and creds.valid:
            _save_token(creds)
    if not creds or not creds.valid:
        if not os.path.exists(CREDS_FILE):
            raise FileNotFoundError(
                "Не найден credentials.json рядом с программой")
        flow = InstalledAppFlow.from_client_secrets_file(CREDS_FILE, SCOPES)
        creds = flow.run_local_server(port=0)
        _save_token(creds)
    _CREDS = creds
    return build("sheets", "v4", credentials=creds, cache_discovery=False)


def _worker_service():
    # свой клиент на каждый поток (httplib2 не потокобезопасен)
    svc = getattr(_tls, "svc", None)
    if svc is None:
        t0 = time.monotonic()
        svc = build("sheets", "v4", credentials=_CREDS, cache_discovery=False)
        _tls.svc = svc
        log(f"build() клиента в потоке: {time.monotonic() - t0:.1f} с")
    return svc


# ---------------- состояние данных: что и когда загрузилось ----------------
SHEET_STATUS_FILE = os.path.join(BASE, "sheets_search_status.json")
SHEET_STATUS = {}     # "книга|gid" -> {book, gid, title, state: ok|stale|error, rows, sec, ts, why}


def load_sheet_status():
    global SHEET_STATUS
    try:
        if os.path.exists(SHEET_STATUS_FILE):
            with open(SHEET_STATUS_FILE, encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict):
                SHEET_STATUS = d
    except Exception:
        log("Файл состояния данных повреждён — начнём заново", exc=True)


def _update_sheet_status(all_sheets, sec_map, titles, fail_why, book_fail, found, previous):
    """После загрузки: по каждому нужному листу — загружен / взят из прошлой загрузки / нет данных."""
    global SHEET_STATUS
    now = time.time()
    prev_rows = {}
    for r in previous:
        k = (r["book"], r["gid"])
        prev_rows[k] = prev_rows.get(k, 0) + 1
    new = {}
    for (book, gid) in sorted(all_sheets):
        key = f"{book}|{gid}"
        old = SHEET_STATUS.get(key, {})
        title = titles.get((book, gid)) or old.get("title") or f"gid {gid}"
        if (book, gid) in sec_map:
            rows, sec = sec_map[(book, gid)]
            new[key] = {"book": book, "gid": gid, "title": title, "state": "ok", "rows": rows,
                        "sec": round(sec, 1), "ts": now, "why": ""}
            continue
        if book in book_fail:
            why = "нет доступа к книге: " + book_fail[book]
        elif (book, gid) not in found:
            why = "лист не найден в книге (удалён или переименован?)"
        else:
            why = fail_why.get((book, gid), "не загрузился")
        had = prev_rows.get((book, gid), 0)
        new[key] = {"book": book, "gid": gid, "title": title, "state": "stale" if had else "error",
                    "rows": had or old.get("rows", 0), "sec": 0, "ts": old.get("ts", 0), "why": why}
    SHEET_STATUS = new
    try:
        tmp = SHEET_STATUS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(new, f, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, SHEET_STATUS_FILE)
    except Exception:
        log("Не удалось сохранить состояние данных", exc=True)


_SHEET_RECORDS = {}      # (книга, gid) -> (отпечаток данных листа, записи): неизменившиеся листы не пересобираются


def load_all(service, progress=None, errors=None, previous=None):
    # Параллельная загрузка листов. Упавшие листы перезапрашиваются (до 3 попыток), а если
    # лист так и не загрузился — берём его из прошлой загрузки, а не теряем всю базу.
    all_sheets = set()
    for mode in MODES.values():
        all_sheets.update(mode["vacancies"])
        all_sheets.update(mode["rates"])
    if errors is None:
        errors = []
    previous = previous or []
    t_all = time.monotonic()
    books = list(SPREADSHEETS.items())
    parallel = _CREDS is not None
    if parallel and not _CREDS.valid:
        try:
            _CREDS.refresh(_FastRequest())
        except Exception:
            log("Не удалось обновить токен перед загрузкой", exc=True)

    if _CREDS is None:
        raise RuntimeError("нет авторизации Google")

    def session():
        # свой сеанс на каждый поток; requests понимает прокси (в т.ч. системный)
        # и корректно работает через HTTP CONNECT — в отличие от httplib2
        sess = getattr(_tls, "sess", None)
        if sess is None:
            try:
                sess = AuthorizedSession(_CREDS, refresh_timeout=30)
            except TypeError:
                sess = AuthorizedSession(_CREDS)
            _tls.sess = sess
        return sess

    def api_get(url, params, timeout, tries=3):
        last = None
        for i in range(tries):
            try:
                resp = session().get(url, params=params, timeout=timeout)
                if resp.status_code == 200:
                    return resp.json()
                err = RuntimeError(f"HTTP {resp.status_code}: {resp.text[:160]}")
                if resp.status_code not in (408, 429, 500, 502, 503, 504):
                    raise err
                last = err
            except requests.RequestException as e:
                last = e
            if i < tries - 1:
                time.sleep(1.2 * (i + 1))
        raise last

    def fetch_meta(book_id):
        return api_get(f"https://sheets.googleapis.com/v4/spreadsheets/{book_id}",
                       {"fields": "sheets.properties(sheetId,title)"}, (8, 40))

    def fetch_sheet(book_id, title):
        t0 = time.monotonic()
        rng = "'" + title.replace("'", "''") + "'"
        data = api_get(
            f"https://sheets.googleapis.com/v4/spreadsheets/{book_id}/values/"
            + urllib.parse.quote(rng, safe=""),
            {"valueRenderOption": "FORMATTED_VALUE"}, (10, 150), tries=1)
        return data.get("values", []), time.monotonic() - t0

    # через прокси много одновременных соединений только мешают
    workers = (3 if NET.get("effective") else 6) if parallel else 1
    results = {}
    failed = []
    fail_why = {}     # (книга, gid) -> короткая причина последней ошибки
    sec_map, titles, book_fail, found = {}, {}, {}, set()    # для экрана «Состояние данных»
    with ThreadPoolExecutor(max_workers=workers) as ex:
        if progress:
            progress("читаю список листов…")
        socket.setdefaulttimeout(20)    # список листов — крошечный запрос
        meta_f = {ex.submit(fetch_meta, bid): (n, name, bid)
                  for n, (name, bid) in enumerate(books)}
        tasks = []
        for fut in as_completed(meta_f):
            n, name, bid = meta_f[fut]
            try:
                meta = fut.result()
            except Exception as e:
                log(f"Книга '{name}' ({bid}): ОШИБКА доступа: {e}", exc=True)
                errors.append(name)
                book_fail[name] = f"{type(e).__name__}: {str(e)[:70]}"
                old = [r for r in previous if r["book"] == name]
                if old:
                    results[(n, 0)] = ("__stale__", old)
                continue
            book_sheets = [(x["properties"]["title"], x["properties"]["sheetId"])
                           for x in meta["sheets"]]
            log(f"Книга '{name}': листов {len(book_sheets)}: {book_sheets}")
            sheets = [x["properties"] for x in meta["sheets"]
                      if (name, x["properties"]["sheetId"]) in all_sheets]
            for x_ in sheets:
                found.add((name, x_["sheetId"]))
                titles[(name, x_["sheetId"])] = x_["title"]
            if not sheets:
                log(f"Книга '{name}': нужные листы НЕ НАЙДЕНЫ. "
                    f"Ищем: {sorted(g for b, g in all_sheets if b == name)}")
                continue
            for k, props in enumerate(sheets):
                tasks.append((n, k, name, bid, props))

        socket.setdefaulttimeout(180)   # данные листов тяжёлые — даём серверу время
        sheet_f = {ex.submit(fetch_sheet, t[3], t[4]["title"]): t for t in tasks}
        done_n = 0
        for fut in as_completed(sheet_f):
            t = sheet_f[fut]
            n, k, name, bid, props = t
            done_n += 1
            try:
                rows, sec = fut.result()
            except Exception as e:
                log(f"Лист '{name}/{props['title']}': ОШИБКА загрузки: {e}")
                fail_why[(name, props["sheetId"])] = f"{type(e).__name__}: {str(e)[:70]}"
                failed.append(t)
                continue
            results[(n, k)] = (name, bid, props, rows)
            sec_map[(name, props["sheetId"])] = (len(rows), sec)
            log(f"Книга '{name}' / лист '{props['title']}' (gid {props['sheetId']}): "
                f"строк {len(rows)}, {sec:.1f} с")
            if progress:
                progress(f"листов {done_n}/{len(tasks)} · {name} / {props['title']}")

    # повторные попытки для упавших листов
    for attempt in range(2):
        if not failed:
            break
        if progress:
            progress(f"повторяю {len(failed)} лист(ов) · попытка {attempt + 2} из 3")
        time.sleep(1.5 * (attempt + 1))
        still = []
        with ThreadPoolExecutor(max_workers=min(2, len(failed)) if parallel else 1) as ex2:
            fut2 = {ex2.submit(fetch_sheet, t[3], t[4]["title"]): t for t in failed}
            for f in as_completed(fut2):
                t = fut2[f]
                n, k, name, bid, props = t
                try:
                    rows, sec = f.result()
                except Exception as e:
                    log(f"Лист '{name}/{props['title']}': повтор не удался: {e}")
                    fail_why[(name, props["sheetId"])] = f"{type(e).__name__}: {str(e)[:70]}"
                    still.append(t)
                    continue
                results[(n, k)] = (name, bid, props, rows)
                sec_map[(name, props["sheetId"])] = (len(rows), sec)
                log(f"Лист '{name}/{props['title']}': загружен с повтора, "
                    f"строк {len(rows)}, {sec:.1f} с")
        failed = still
    for n, k, name, bid, props in failed:
        why = fail_why.get((name, props["sheetId"]), "")
        errors.append(f"{name} / {props['title']}" + (f" [{why}]" if why else ""))
        old = [r for r in previous if r["book"] == name and r["gid"] == props["sheetId"]]
        if old:
            results[(n, k)] = ("__stale__", old)
            log(f"Лист '{name}/{props['title']}': взят из прошлой загрузки ({len(old)} строк)")

    try:
        _update_sheet_status(all_sheets, sec_map, titles, fail_why, book_fail, found, previous)
    except Exception:
        log("ОШИБКА учёта состояния данных", exc=True)
    records = []
    reused = 0
    for key in sorted(results):
        entry = results[key]
        if entry[0] == "__stale__":
            records.extend(entry[1])
            continue
        book_name, book_id, props, rows = entry
        sheet_key = (book_name, props["sheetId"])
        sheet_sig = hashlib.md5(repr(rows).encode("utf-8", "replace")).hexdigest()
        prev_sheet = _SHEET_RECORDS.get(sheet_key)
        if prev_sheet and prev_sheet[0] == sheet_sig:        # лист не менялся — берём прошлые записи как есть
            records.extend(prev_sheet[1])
            reused += 1
            continue
        first_new = len(records)
        header = rows[0] if rows else []
        for idx, row in enumerate(rows):
            cells = [str(c) for c in row]
            text = " | ".join(c for c in cells if c.strip())
            if not text:
                continue
            records.append({
                "book": book_name,
                "book_id": book_id,
                "sheet": props["title"],
                "gid": props["sheetId"],
                "row": idx + 1,
                "cells": cells,
                "header": header,
                "text": text,
                "search": norm(text),
            })
        _SHEET_RECORDS[sheet_key] = (sheet_sig, records[first_new:])
    try:
        annotate_cooper(records)
    except Exception:
        log("ОШИБКА разметки Купера", exc=True)
    log(f"load_all итог: {len(records)} записей за {time.monotonic() - t_all:.1f} с, "
        f"листов без изменений (не пересобирал): {reused}"
        + (f", не обновились: {errors}" if errors else ""))
    return records


# ---------------- вкладка «Записи»: ссылки на лидов, которых записал ----------------
LEADS_FILE = os.path.join(BASE, "sheets_search_leads.json")
_URL_RE = re.compile(r"https?://[^\s<>\"']+", re.I)
LEAD_PROJECTS = ["Лента Онлайн", "Лента Оффлайн", "Купер", "Купер ГПХ", "ТВС", "Ригла", "Окей",
                 "Лента Дом", "Озон Фреш", "Бриз", "Фаберлик", "Гринн", "ВкусВилл"]


def extract_links(text):
    """Все ссылки из вставленного текста (по одной на лида), без хвостовой пунктуации."""
    out = []
    for m in _URL_RE.finditer(text or ""):
        u = m.group(0).rstrip(".,;:)]}»")
        if u and u not in out:
            out.append(u)
    return out


def lead_id(url):
    m = re.search(r"/leads/detail/(\d+)", url) or re.search(r"(?<!\d)(\d{6,})(?!\d)", url)
    return m.group(1) if m else ""


def lead_key(url):
    """Ключ для поиска дублей: номер лида, а если его нет — адрес без параметров."""
    i = lead_id(url)
    if i:
        return "lead:" + i
    return re.sub(r"[?#].*$", "", url.lower()).rstrip("/")


def load_leads():
    try:
        if os.path.exists(LEADS_FILE):
            with open(LEADS_FILE, encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict) and isinstance(d.get("items"), list):
                return [x for x in d["items"] if isinstance(x, dict) and x.get("url")]
    except Exception:
        log("Файл записей повреждён", exc=True)
        try:
            os.replace(LEADS_FILE, LEADS_FILE + ".bad")      # не затираем — вдруг можно восстановить
        except OSError:
            pass
    return []


def save_leads(items):
    try:
        tmp = LEADS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"v": 1, "items": items}, f, ensure_ascii=False, indent=0)
        os.replace(tmp, LEADS_FILE)
        return True
    except Exception:
        log("Не удалось сохранить записи", exc=True)
        return False


# ---------------- автообновление программы ----------------
UPDATE_APP_PATH = os.environ.get("TVS_APP_PATH", "")      # путь запущенного .py (его задаёт лаунчер)


def _version_key(v):
    return tuple(int(x) for x in re.findall(r"\d+", v or ""))


def script_version(text):
    m = re.search(r'^APP_VERSION\s*=\s*"([^"]+)"', text or "", re.M)
    return m.group(1) if m else ""


UPDATE_FOLDER_NAME = "TVS_updates"      # так называется папка с обновлениями на всех компьютерах
UPDATE_PUBKEY_PATH = os.environ.get("TVS_PUBKEY_PATH", "")    # открытый ключ, вшитый в exe (задаёт лаунчер)


def verify_signature(data, sig, pub_pem):
    """Подпись RSA (PKCS#1 v1.5, SHA-256) файла обновления. Подписывает владелец (publish.py)."""
    try:
        import rsa
        rsa.verify(data, sig, rsa.PublicKey.load_pkcs1(pub_pem))
        return True
    except ImportError:
        pass
    except Exception:
        return False
    try:
        from cryptography.hazmat.primitives import hashes, serialization
        from cryptography.hazmat.primitives.asymmetric import padding
        serialization.load_pem_public_key(pub_pem).verify(sig, data, padding.PKCS1v15(), hashes.SHA256())
        return True
    except Exception:
        return False


def load_update_pubkey():
    try:
        with open(UPDATE_PUBKEY_PATH, "rb") as f:
            k = f.read()
            if k.strip():
                return k
    except OSError:
        pass
    return UPDATE_PUBKEY.replace("\\n", "\n").encode("utf-8") if UPDATE_PUBKEY else b""


def find_update_source(budget=4.0):
    """Ищет папку TVS_updates (с sheets_search.py и подписью) на всех дисках и в папках пользователя:
    на любом компьютере она может лежать на C, D и т. д. Возвращает путь или пустую строку."""
    t0 = time.monotonic()
    roots = [APP_DIR, os.path.dirname(APP_DIR)]                    # рядом с программой
    if os.name == "nt":
        import string
        roots += [f"{c}:\\" for c in string.ascii_uppercase if os.path.exists(f"{c}:\\")]
    home = os.path.expanduser("~")
    roots.append(home)
    for sub in ("Desktop", "Documents", "Downloads", "Yandex.Disk", "YandexDisk", "Яндекс.Диск",
                "OneDrive", "Google Drive", "Мой диск", "Dropbox"):
        roots.append(os.path.join(home, sub))
    seen = set()

    def ok(d):
        return os.path.isfile(os.path.join(d, "sheets_search.py")) and os.path.isfile(os.path.join(d, "sheets_search.py.sig"))
    for r in roots:
        if time.monotonic() - t0 > budget:
            break
        cand = [os.path.join(r, UPDATE_FOLDER_NAME)]
        try:
            for name in os.listdir(r):
                if time.monotonic() - t0 > budget:
                    break
                cand.append(os.path.join(r, name, UPDATE_FOLDER_NAME))
        except OSError:
            pass
        for d in cand:
            if d not in seen:
                seen.add(d)
                try:
                    if ok(d):
                        return d
                except OSError:
                    pass
    return ""


def read_update_source(src, timeout=8):
    """Папка (или путь к sheets_search.py) либо ссылка http(s) на файл. -> (байты файла, байты подписи, ошибка)."""
    try:
        src = (src or "").strip().strip('"')
        if not src:
            return None, None, "источник не задан"
        if re.match(r"https?://", src, re.I):
            def get(u):
                req = urllib.request.Request(u, headers={"User-Agent": "TochnoVSrok-updater"})
                with urllib.request.urlopen(req, timeout=timeout) as r:
                    return r.read()
            data, sig = get(src), get(src + ".sig")
        elif src.lower().endswith(".zip"):               # TVS_update.zip: файл программы и подпись в одном архиве
            import zipfile
            with zipfile.ZipFile(src) as z:
                data, sig = z.read("sheets_search.py"), z.read("sheets_search.py.sig")
        else:
            path = src if src.lower().endswith(".py") else os.path.join(src, "sheets_search.py")
            with open(path, "rb") as f:
                data = f.read()
            with open(path + ".sig", "rb") as f:
                sig = f.read()
        return data, base64.b64decode(sig.strip()), ""
    except Exception as e:
        return None, None, f"{type(e).__name__}: {str(e)[:100]}"


def is_gsheet_source(src):
    s = (src or "").strip().strip('"')
    return bool(re.match(r"(?i)^gsheet:", s) or re.search(r"docs\.google\.com/spreadsheets/d/", s))


def gsheet_source_id(src):
    s = (src or "").strip().strip('"')
    m = re.match(r"(?i)^gsheet:\s*(.+)$", s)
    if m:
        s = m.group(1).strip()
    m = re.search(r"/spreadsheets/d/([A-Za-z0-9_\-]+)", s)
    return m.group(1) if m else s


def parse_gsheet_package(cells):
    """Столбец A листа «pkg»: версия, sha256, число частей, затем части base64. -> (байты файла, байты подписи, ошибка)."""
    import zipfile
    import io
    if len(cells) < 4:
        return None, None, "на листе pkg нет обновления"
    n = int(cells[2])
    parts = cells[3:3 + n]
    if len(parts) < n or not all(parts):
        return None, None, "пакет на листе pkg неполный (возможно, идёт публикация) — повторите через минуту"
    raw = base64.b64decode("".join(parts))
    if hashlib.sha256(raw).hexdigest() != str(cells[1]).strip():
        return None, None, "контрольная сумма пакета не совпала (возможно, идёт публикация) — повторите через минуту"
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        data, sig = z.read("sheets_search.py"), z.read("sheets_search.py.sig")
    return data, base64.b64decode(sig.strip()), ""


def read_gsheet_source(src):
    """Обновление из Google-таблицы (лист pkg), куда его кладёт publish.py. -> (байты файла, байты подписи, ошибка)."""
    try:
        if _CREDS is None:
            return None, None, "вход в Google ещё не выполнен — повторите после загрузки базы"
        svc = build("sheets", "v4", credentials=_CREDS, cache_discovery=False)    # свой клиент: этот код идёт в потоке
        rows = svc.spreadsheets().values().get(spreadsheetId=gsheet_source_id(src),
                                               range="pkg!A1:A200").execute().get("values", [])
        return parse_gsheet_package([r[0] if r else "" for r in rows])
    except Exception as e:
        return None, None, f"{type(e).__name__}: {str(e)[:100]}"


def validate_script(text):
    """Пустая строка — файл годится; иначе причина."""
    if len(text) < 100_000 or "class App" not in text or "APP_NAME" not in text:
        return "файл не похож на программу"
    if not script_version(text):
        return "в файле нет APP_VERSION"
    try:
        compile(text, "sheets_search.py", "exec")
    except SyntaxError as e:
        return f"ошибка в коде: {e}"
    return ""


# ---------------- метки «новое» ----------------
SEEN_FILE = os.path.join(BASE, "sheets_search_seen.json")
NEW_TTL = 24 * 3600            # метка «новое» живёт сутки
REOPEN_SEC = 2 * 24 * 3600     # вакансия пропала на 2+ дня и вернулась — снова «новая»
VAC_SHEET_MODE = {sh: m_ for m_, cfg_ in MODES.items() for sh in cfg_["vacancies"]}


def vac_key(mode, k, n):
    """Короткий ключ вакансии (вкладка + ТК + город + адрес + должность + услуга)."""
    raw = f"{mode}|{norm(k.get('тк', ''))}|{n['city']}|{n['addr']}|{n['job']}|{n['usl']}"
    return hashlib.md5(raw.encode("utf-8")).hexdigest()[:16]


def load_seen():
    try:
        if os.path.exists(SEEN_FILE):
            with open(SEEN_FILE, encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict) and isinstance(d.get("items"), dict):
                return d["items"]
    except Exception:
        log("Файл меток «новое» повреждён — начинаем заново", exc=True)
    return {}


def save_seen(items):
    try:
        tmp = SEEN_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"v": 1, "items": items}, f, separators=(",", ":"))
        os.replace(tmp, SEEN_FILE)
    except Exception:
        log("Не удалось сохранить метки «новое»", exc=True)


def update_seen(records, seen, now=None):
    """Запоминает, когда каждая актуальная вакансия впервые появилась.
    Первый запуск (файла нет) — всё считается старым, чтобы не помечать всю базу.
    -> (новый словарь, сколько вакансий «новые» за последние сутки)"""
    now = now or time.time()
    baseline = not seen
    cur = set()
    for rec in records:
        m = VAC_SHEET_MODE.get((rec["book"], rec["gid"]))
        if not m:
            continue
        try:
            if not rec_active(rec):
                continue
            _r, k, n = _ev_entry(rec)
        except Exception:
            continue
        if n["addr"] and not n["city"].startswith("город") and norm(k.get("тк", "")).strip() != "тк":
            cur.add(vac_key(m, k, n))
    if not cur:
        return seen, 0
    out = {key: dict(v) for key, v in seen.items()}
    for key in cur:
        e = out.get(key)
        if e is None:
            out[key] = {"f": 0 if baseline else int(now)}
        else:
            g = e.pop("g", None)
            if g and now - g >= REOPEN_SEC:
                e["f"] = int(now)
    for key in list(out):
        if key in cur:
            continue
        e = out[key]
        if "g" not in e:
            e["g"] = int(now)
        elif now - e["g"] > 120 * 86400:
            del out[key]
    fresh = sum(1 for key in cur if out[key].get("f") and now - out[key]["f"] < NEW_TTL)
    return out, fresh


# ---------------- примерный доход за месяц ----------------
def _fl(v):
    try:
        t = clean_rate(str(v if v is not None else ""))
        return float(t.replace(",", ".")) if t else None
    except ValueError:
        return None


_SCHED_PAIR = re.compile(r"(?<![\d/:.,])([1-7])\s*(?:/|х|x|\*|через)\s*([1-7])(?![\d/:.])", re.I)
_HOURS_WORD = re.compile(r"(?<![\d:.,/])(\d{1,2})(?:[.,]5)?\s*(?:ч\b|час)", re.I)
_TIME_RANGE = re.compile(r"(?<![\d:.])(\d{1,2})[:.](\d{2})\s*[-–—]\s*(\d{1,2})[:.](\d{2})(?!\d)")
_FROM_TO = re.compile(r"(?<![а-я])с\s*(\d{1,2})(?:[:.]\d{2})?\s*до\s*(\d{1,2})(?:[:.]\d{2})?(?!\d)", re.I)
_HOUR_DASH = re.compile(r"(?<![\d:.,/])(\d{1,2})\s*[-–—]\s*(\d{1,2})(?![\d:.,/])")


def parse_schedule(text, d_shifts=15.0, d_hours=12.0):
    """График -> (смен в месяц, часов в смене, смены взяты по умолчанию?, часы по умолчанию?).
    «2/2 по 12 ч» -> 15.2 смены × 12 ч; «5/2, 09:00-18:00» -> 21.7 × 9."""
    t = norm(text or "")
    shifts = hours = None
    m = re.search(r"(?<![\d.])(\d{1,2})\s*смен\w*\s+в\s+мес", t)
    if m and 2 <= int(m.group(1)) <= 31:
        shifts = float(m.group(1))
    if shifts is None:
        m = _SCHED_PAIR.search(t)
        if m:
            a, b = int(m.group(1)), int(m.group(2))
            shifts = 30.4 * a / (a + b)
        elif re.search(r"пятидневк|(?<!\d)5\s*дн(?:ей|я)", t):
            shifts = 30.4 * 5 / 7
        elif re.search(r"шестидневк|(?<!\d)6\s*дн(?:ей|я)", t):
            shifts = 30.4 * 6 / 7
    m = _HOURS_WORD.search(t)
    if m and 3 <= int(m.group(1)) <= 14:
        hours = float(m.group(1))
    if hours is None:
        m = _TIME_RANGE.search(t)
        if m:
            h_ = ((int(m.group(3)) + int(m.group(4)) / 60.0) - (int(m.group(1)) + int(m.group(2)) / 60.0)) % 24
            if 3 <= h_ <= 14:
                hours = round(h_ * 2) / 2
    if hours is None:
        m = _FROM_TO.search(t)
        if m:
            h_ = (int(m.group(2)) - int(m.group(1))) % 24
            if 3 <= h_ <= 14:
                hours = float(h_)
    if hours is None:
        m = _HOUR_DASH.search(t)
        if m:
            a_, b_ = int(m.group(1)), int(m.group(2))
            if 0 <= a_ <= 23 and 1 <= b_ <= 24 and a_ != b_ and 6 <= (b_ - a_) % 24 <= 14:
                hours = float((b_ - a_) % 24)
    return (shifts or d_shifts, hours or d_hours, shifts is None, hours is None)


def estimate_income(inc, graph, A):
    """Примерный доход за месяц по структуре ставки inc (её собирает _calc_vac) и графику.
    A — допущения из настроек: shifts, hours, picks, units, orders, km."""
    if not inc:
        return ""
    shifts, hrs, d_s, d_h = parse_schedule(graph, A["shifts"], A["hours"])
    H = shifts * hrs
    kind = inc.get("kind")
    vals, extra = [], ""
    if kind == "picker":
        h = _fl(inc.get("hourly"))
        if h is None:
            return ""
        p = _fl(inc.get("peak")) or 0.0
        vals = [(h + p * A["picks"]) * H]
        if p:
            extra = f", {A['picks']:g} пик/ч"
    elif kind == "universal":
        h = _fl((inc.get("vals") or [None])[0])
        if h is None:
            return ""
        r = _fl(inc.get("rtz")) or 0.0
        vals = [(h + r * A["units"]) * H]
        if r:
            extra = f", РТЗ {A['units']:g}/ч"
    elif kind == "вело":
        b = inc.get("b") or {}
        hr, od = _fl(b.get("hour")) or 0.0, _fl(b.get("order")) or 0.0
        if not (hr or od):
            return ""
        vals = [(hr + od * A["orders"]) * H]
        if od:
            extra = f", {A['orders']:g} зак/ч"
    elif kind == "авто":
        b = inc.get("b") or {}
        d, hr, pk = _fl(b.get("delivery")), _fl(b.get("hour")) or 0.0, _fl(b.get("pickup")) or 0.0
        if d is None and not hr:
            return ""
        q, r = _fl(b.get("km_quota")), _fl(b.get("km_rate"))
        km_extra = 0.0
        if r and (q is None or q <= 0 or A["km"] > q):
            km_extra = r * A["km"]          # сверх квоты платят за все километры (как в таблице)
        vals = [(hr + ((d or 0.0) + pk + km_extra) * A["orders"]) * H]
        extra = f", {A['orders']:g} зак/ч, {A['km']:g} км" + (" + почасовая" if hr else "")
    else:
        vs = [_fl(x) for x in (inc.get("vals") or [])]
        vals = [v * H for v in vs if v]
        if not vals:
            return ""
    lo, hi = min(vals), max(vals)

    def money(x):
        return f"{int(round(x / 100.0)) * 100:,}".replace(",", " ")
    txt = money(lo) if hi - lo < 100 else f"{money(lo)}–{money(hi)}"
    sched = f"{shifts:.0f} смен × {hrs:g} ч"
    dfl = [n for n, d in (("смены", d_s), ("часы", d_h)) if d]
    if dfl:
        sched += f" (по умолч.: {', '.join(dfl)})"
    return f"≈ {txt} ₽ · {sched}{extra}"


def _vac_snapshot(records):
    """Актуальные вакансии по режимам: адреса и позиции (адрес+должность+услуга)."""
    sheet_mode = {}
    for m, cfg in MODES.items():
        for sh in cfg["vacancies"]:
            sheet_mode[sh] = m
    addrs, vacs = {}, Counter()
    for rec in records:
        m = sheet_mode.get((rec["book"], rec["gid"]))
        if not m:
            continue
        try:
            if not rec_active(rec):
                continue
            _r, k, n = _ev_entry(rec)
        except Exception:
            continue
        if not n["addr"]:
            continue
        a = (m, n["city"], n["addr"])
        if a not in addrs:
            addrs[a] = (m, (k.get("город", "") or "").strip(), (k.get("адрес", "") or "").strip())
        vacs[a + (n["job"], n["usl"])] += 1
    return addrs, vacs


def diff_records(old, new):
    """Что изменилось между прошлой и новой загрузкой (только актуальные вакансии + строки тарифов)."""
    oa, ov = _vac_snapshot(old)
    na, nv = _vac_snapshot(new)
    fmt = lambda t: f"{t[0]} · " + ", ".join(x for x in (t[1], t[2]) if x)
    added = sorted(fmt(na[a]) for a in na.keys() - oa.keys())
    removed = sorted(fmt(oa[a]) for a in oa.keys() - na.keys())
    vac_add = sum((nv - ov).values())
    vac_del = sum((ov - nv).values())
    rate_sheets = set()
    for cfg in MODES.values():
        rate_sheets.update(cfg["rates"])
    orc = Counter((r["gid"], r["text"]) for r in old if (r["book"], r["gid"]) in rate_sheets)
    nrc = Counter((r["gid"], r["text"]) for r in new if (r["book"], r["gid"]) in rate_sheets)
    rate_add, rate_del = sum((nrc - orc).values()), sum((orc - nrc).values())
    return {"added": added, "removed": removed, "vac_add": vac_add, "vac_del": vac_del,
            "rate_add": rate_add, "rate_del": rate_del}


def diff_summary(d):
    if not d:
        return ""
    if not (d["added"] or d["removed"] or d["vac_add"] or d["vac_del"] or d["rate_add"] or d["rate_del"]):
        return "изменений нет"
    parts = [f"адресов: +{len(d['added'])} / −{len(d['removed'])}"]
    if d["vac_add"] or d["vac_del"]:
        parts.append(f"вакансий: +{d['vac_add']} / −{d['vac_del']}")
    if d["rate_add"] or d["rate_del"]:
        parts.append(f"строк тарифов: +{d['rate_add']} / −{d['rate_del']}")
    return " · ".join(parts)


def log_diff(d, limit=60):
    if d is None:
        return
    log("ИЗМЕНЕНИЯ БАЗЫ: " + diff_summary(d))
    for title, key, sign in (("Новые адреса", "added", "+"), ("Пропали адреса", "removed", "−")):
        lst = d[key]
        if not lst:
            continue
        log(f"  {title} ({len(lst)}):")
        for x in lst[:limit]:
            log(f"    {sign} {x}")
        if len(lst) > limit:
            log(f"    … и ещё {len(lst) - limit}")


def build_summary(records, diff=None, audit=None):
    """Текст сводки по базе: сколько вакансий и адресов по режимам, топ городов и должностей, изменения."""
    sheet_mode = {}
    for m, cfg in MODES.items():
        for sh in cfg["vacancies"]:
            sheet_mode[sh] = m
    per = {m: {"rows": 0, "active": 0, "addrs": set(), "cities": Counter(), "jobs": Counter()} for m in MODES}
    for rec in records:
        m = sheet_mode.get((rec["book"], rec["gid"]))
        if not m:
            continue
        try:
            _r, k, n = _ev_entry(rec)
            act = rec_active(rec)
        except Exception:
            continue
        if not n["addr"]:
            continue
        d = per[m]
        d["rows"] += 1
        if not act:
            continue
        d["active"] += 1
        d["addrs"].add((n["city"], n["addr"]))
        d["cities"][(k.get("город", "") or "").strip() or "—"] += 1
        d["jobs"][(k.get("должность", "") or "").strip() or "—"] += 1
    lines = ["СВОДКА ПО БАЗЕ", ""]
    for m in MODES:
        d = per[m]
        lines.append(m.upper())
        if not d["rows"]:
            lines += ["  данных нет", ""]
            continue
        lines.append(f"  Строк с адресом: {d['rows']} · актуальных: {d['active']} · "
                     f"закрытых или с пустой актуальностью: {d['rows'] - d['active']}")
        lines.append(f"  Адресов с актуальными вакансиями: {len(d['addrs'])}")
        if d["cities"]:
            lines.append("  Города (актуальных вакансий): "
                         + ", ".join(f"{c} — {v}" for c, v in d["cities"].most_common(8)))
        if d["jobs"]:
            lines.append("  Должности: " + ", ".join(f"{c} — {v}" for c, v in d["jobs"].most_common(6)))
        lines.append("")
    lines.append("С ПРОШЛОЙ ЗАГРУЗКИ")
    if diff is None:
        lines.append("  пока нет данных для сравнения (нужна ещё одна загрузка)")
    else:
        lines.append("  " + diff_summary(diff))
        for title, key, sign in (("Новые адреса", "added", "+"), ("Пропали адреса", "removed", "−")):
            lst = diff.get(key) or []
            if lst:
                lines.append(f"  {title} ({len(lst)}):")
                lines += [f"    {sign} {x}" for x in lst[:15]]
                if len(lst) > 15:
                    lines.append(f"    … и ещё {len(lst) - 15}")
    if audit and (audit.get("miss") or audit.get("partial")):
        lines += ["", "СТАВКИ", f"  без ставки: {audit.get('miss', 0)} · без РТЗ (неполные): {audit.get('partial', 0)}"]
    return "\n".join(lines)


_CACHE_SIG = None


def save_cache(records):
    # Пишем в фоне после удачной загрузки; "search" не храним — пересчитаем при чтении.
    # Если база не изменилась с прошлого сохранения — файл не трогаем.
    global _CACHE_SIG
    try:
        sig = hash(tuple((r["gid"], r["row"], r["text"]) for r in records))
        if sig == _CACHE_SIG and os.path.exists(CACHE_FILE):
            return
        slim = [{k: v for k, v in r.items() if k != "search"} for r in records]
        data = json.dumps({"v": CACHE_VERSION, "saved": time.time(), "records": slim},
                          ensure_ascii=False)               # json.dumps быстрее потокового json.dump
        tmp = CACHE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(data)
        os.replace(tmp, CACHE_FILE)
        _CACHE_SIG = sig
    except Exception:
        log("Не удалось сохранить кэш", exc=True)


def load_cache():
    # -> (records, datetime сохранения) или None
    try:
        if not os.path.exists(CACHE_FILE):
            return None
        with open(CACHE_FILE, encoding="utf-8") as f:
            d = json.load(f)
        if d.get("v") != CACHE_VERSION or not d.get("records"):
            return None
        recs = d["records"]
        for r in recs:
            r["search"] = norm(r["text"])
        return recs, datetime.datetime.fromtimestamp(d["saved"])
    except Exception:
        log("Кэш повреждён — игнорирую", exc=True)
        return None


COMMON_PROXY_PORTS = (12334, 7897, 7890, 7891, 10809, 10808, 1080, 2080, 20171, 8888, 8080, 3128)
PROBE_HOSTS = ("sheets.googleapis.com", "oauth2.googleapis.com", "www.google.com")


def effective_proxy(mode, url):
    # mode: auto — системный прокси Windows (если включён), manual — свой, off — без прокси
    if mode == "off":
        return ""
    if mode == "manual":
        u = (url or "").strip()
        if u and "://" not in u:
            u = "http://" + u
        return u
    try:
        px = urllib.request.getproxies()
    except Exception:
        px = {}
    u = px.get("https") or px.get("http") or ""
    if u and "://" not in u:
        u = "http://" + u
    if u.lower().startswith("socks"):
        return ""          # без PySocks такие прокси не поддерживаются
    return u


def _local_proxy_alive(eff):
    # Локальный прокси (Clash и т.п.) считаем живым, только если его порт отвечает.
    try:
        u = urllib.parse.urlparse(eff)
        host, port = u.hostname, u.port
    except Exception:
        return True
    if host not in ("127.0.0.1", "localhost", "::1") or not port:
        return True
    try:
        socket.create_connection((host, port), 0.6).close()
        return True
    except OSError:
        return False


def apply_network_settings(mode, url):
    # Прокси передаём через переменные окружения: их понимают и Google-клиент (httplib2),
    # и requests (обновление входа), и urllib (карта).
    eff = effective_proxy(mode, url)
    keys = ("HTTP_PROXY", "HTTPS_PROXY", "http_proxy", "https_proxy")
    if eff:
        for k in keys:
            os.environ[k] = eff
        os.environ["NO_PROXY"] = os.environ["no_proxy"] = "localhost,127.0.0.1,::1"
    elif mode == "off" or mode == "manual":
        for k in keys:
            os.environ.pop(k, None)
        os.environ["NO_PROXY"] = os.environ["no_proxy"] = "*"      # и реестр Windows тоже игнорировать
    NET["effective"] = eff
    state = (mode, eff)
    if NET.get("last") != state:
        NET["last"] = state
        log(f"Сеть: режим «{mode}», прокси: {eff or 'нет (напрямую)'}")
    return eff


def test_connection(proxy="", timeout=10):
    # -> (ok, секунды, текст). Любой HTTP-ответ Google = соединение работает.
    handler = urllib.request.ProxyHandler({"http": proxy, "https": proxy} if proxy else {})
    opener = urllib.request.build_opener(handler)
    t0 = time.monotonic()
    try:
        with opener.open("https://sheets.googleapis.com/$discovery/rest?version=v4",
                         timeout=timeout) as r:
            r.read(200)
        return True, time.monotonic() - t0, "ответ получен"
    except urllib.error.HTTPError as e:
        return True, time.monotonic() - t0, f"ответ получен (HTTP {e.code})"
    except Exception as e:
        return False, time.monotonic() - t0, f"{type(e).__name__}: {e}"


def detect_local_proxy():
    # Ищет на этом компьютере прокси (Clash/V2Ray и т.п.), через который открывается Google.
    open_ports = []
    for port in COMMON_PROXY_PORTS:
        try:
            socket.create_connection(("127.0.0.1", port), 0.4).close()
            open_ports.append(port)
        except OSError:
            pass
    log(f"[прокси] открытые локальные порты: {open_ports}")
    for port in open_ports:
        url = f"http://127.0.0.1:{port}"
        ok, dt, msg = test_connection(url, 10)
        log(f"[прокси] {url}: {'РАБОТАЕТ' if ok else 'не подходит'} ({dt:.1f} с) {msg}")
        if ok:
            return url
    return ""


def _probe_ip(host, ip, timeout=6.0):
    s_ = None
    t0 = time.monotonic()
    try:
        s_ = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        s_.settimeout(timeout)
        s_.connect((ip, 443))
        s_ = ssl.create_default_context().wrap_socket(s_, server_hostname=host)
        return time.monotonic() - t0
    except Exception:
        return None
    finally:
        try:
            if s_:
                s_.close()
        except Exception:
            pass


def probe_google_ips():
    # У Google много адресов, часть из них у провайдера «висит». Проверяем все сразу
    # (до 6 с) и дальше программа подключается только к тем, что отвечают.
    global _LAST_PROBE
    t0 = time.monotonic()
    jobs = []
    for host in PROBE_HOSTS:
        try:
            infos = _orig_getaddrinfo(host, 443, socket.AF_INET, socket.SOCK_STREAM)
        except Exception as e:
            log(f"[адреса] {host}: DNS не отвечает: {e}")
            continue
        for ip in dict.fromkeys(i[4][0] for i in infos):
            jobs.append((host, ip))
    if not jobs:
        return
    with ThreadPoolExecutor(max_workers=16) as ex:
        res = list(ex.map(lambda j: _probe_ip(*j), jobs))
    good = {}
    for (host, ip), dt in zip(jobs, res):
        if dt is not None:
            good.setdefault(host, []).append((dt, ip))
    for host in PROBE_HOSTS:
        lst = sorted(good.get(host, []))
        _GOOD_IPS[host] = [ip for _, ip in lst]
        total = sum(1 for h, _ in jobs if h == host)
        tail = f", лучший {lst[0][1]} за {lst[0][0]:.2f} с" if lst else " — НИ ОДИН"
        log(f"[адреса] {host}: отвечают {len(lst)} из {total}{tail}")
    _LAST_PROBE = time.monotonic()
    log(f"[адреса] проверка заняла {time.monotonic() - t0:.1f} с")


# ---------------- районы города по адресу (OpenStreetMap) ----------------
# В таблице района нет, поэтому определяем его по адресу через открытый геокодер
# Nominatim (OpenStreetMap). Не чаще 1 запроса в секунду, результат запоминается в файле.
DISTRICT_FILE = os.path.join(BASE, "sheets_search_districts.json")
GEO_UA = "TochnoVSrok/1.0 (internal vacancy search tool)"
_DISTRICTS = {}      # "город|адрес" -> {"d": район, "s": подрайон/микрорайон}


def _geo_key(city_n, addr_n):
    return f"{city_n}|{addr_n}"


def load_districts():
    try:
        if os.path.exists(DISTRICT_FILE):
            with open(DISTRICT_FILE, encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict):
                return d
    except Exception:
        log("Кэш районов повреждён — начинаем заново", exc=True)
    return {}


def save_districts():
    try:
        tmp = DISTRICT_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_DISTRICTS, f, ensure_ascii=False)
        os.replace(tmp, DISTRICT_FILE)
    except Exception:
        log("Не удалось сохранить кэш районов", exc=True)


def _clean_geo_address(address, city):
    a = re.sub(r"\b\d{6}\b", "", address or "")
    a = re.sub(r"(?i)\b(рф|россия|российская федерация)\b,?", "", a)
    a = re.sub(r"\(.*?\)", "", a)                      # ориентиры в скобках
    a = re.sub(r"(?i)\b(тц|трц|тк|трк)\b.*$", "", a)     # хвост «ТЦ …»
    a = re.sub(r"\s+", " ", a).strip(" ,;")
    if city and norm(city) not in norm(a):
        a = f"{city}, {a}"
    return a


GEO_VER = 2                      # версия алгоритма: старые «не найдено» перепроверяются
GEO_RETRY_SEC = 14 * 24 * 3600   # «не найдено» перепроверяем раз в 2 недели
_geo_last = [0.0]
_geo_lock_net = threading.Lock()


def _geo_throttle():
    # лимит Nominatim — не чаще 1 запроса в секунду
    with _geo_lock_net:
        wait = 1.05 - (time.time() - _geo_last[0])
        if wait > 0:
            time.sleep(wait)
        _geo_last[0] = time.time()


def geo_fresh(res, city=""):
    """Нужно ли перепроверять запись кэша районов."""
    if not isinstance(res, dict):
        return False
    if is_region_name(norm(city)) and "loc" not in res:       # для областей нужен ещё и населённый пункт
        return False
    if res.get("d") or res.get("s"):
        return True
    return res.get("v", 0) >= GEO_VER and time.time() - res.get("t", 0) < GEO_RETRY_SEC


_STREET_WORDS = (
    (r"\bул(?:ица)?\b\.?", "улица"), (r"\bпр-?кт\b\.?|\bпр-т\b\.?|\bпросп(?:ект)?\b\.?|\bпр\b\.?", "проспект"),
    (r"\bпр-д\b\.?|\bпроезд\b", "проезд"), (r"\bпер(?:еулок)?\b\.?", "переулок"),
    (r"\bб-р\b\.?|\bбул(?:ьвар)?\b\.?", "бульвар"), (r"\bш(?:оссе)?\b\.?", "шоссе"),
    (r"\bнаб(?:ережная)?\b\.?", "набережная"), (r"\bпл(?:ощадь)?\b\.?", "площадь"),
)
_STREET_TYPE_RE = re.compile(r"(?i)\b(улица|проспект|проезд|переулок|бульвар|шоссе|набережная|"
                             r"площадь|аллея|тракт|линия|тупик|просека|мкр|микрорайон)\b")
_HOUSE_IN_RE = re.compile(r"(?i)\b(?:д|дом|зд|здание|вл|влд|владение)\.?\s*(\d+\s?[а-яa-z]?(?:\s?/\s?\d+)?)(?![\w])")
_HOUSE_ONLY_RE = re.compile(r"(?i)^(?:д|дом|вл|влд|зд)?\.?\s*(\d+\s?[а-яa-z]?(?:\s?/\s?\d+)?)$")
_REGION_RE = re.compile(r"(?i)(край|область|обл\.?|республика|респ\.?|автономн|округ\b(?!а))")


def _geo_variants(address, city):
    """Список поисковых запросов от точного к грубому: «улица дом, город, регион»,
    очищенный адрес целиком, «улица, город»."""
    raw = re.sub(r"\b\d{6}\b", "", address or "")
    raw = re.sub(r"(?i)\b(рф|россия|российская федерация)\b", "", raw)
    raw = re.sub(r"\(.*?\)", "", raw)
    parts = [x.strip(" .;") for x in raw.split(",")]
    parts = [x for x in parts if x]
    region, street_i, street, house = "", -1, "", ""
    city_n = norm(city or "")
    for i, part in enumerate(parts):
        pl = part.lower()
        if (not region and _REGION_RE.search(pl) and "г.о" not in pl
                and "городской округ" not in pl and "район" not in pl):
            region = re.sub(r"(?i)^\s*(рф|россия)\s*", "", part)
            continue
        if street_i < 0:
            t = part
            for pat, rep in _STREET_WORDS:
                t = re.sub("(?i)" + pat, rep, t)
            if _STREET_TYPE_RE.search(t) and not re.search(r"(?i)\bтер\b|жилой массив|снт|днт", t):
                street_i, street = i, t
    if street_i >= 0:
        m = _HOUSE_IN_RE.search(street)
        if m:
            house = re.sub(r"\s", "", m.group(1))
            street = (street[:m.start()] + street[m.end():])
        else:
            for part in parts[street_i + 1:]:
                m = _HOUSE_ONLY_RE.match(part.strip())
                if m:
                    house = re.sub(r"\s", "", m.group(1))
                    break
            else:
                m = re.search(r"\s(\d+[а-яa-z]?(?:/\d+)?)\s*$", street, re.I)
                if m and not re.search(r"(?i)мая|лет|года|съезда", street[m.start() - 6:m.start()]):
                    house = m.group(1)
                    street = street[:m.start()]
        street = re.sub(r"\s+", " ", street).strip(" ,.")
    out = []

    def add(q):
        q = re.sub(r"\s+", " ", q).strip(" ,")
        if q and q not in out:
            out.append(q)
    reg = f", {region}" if region else ""
    if street:
        add(f"{street} {house}, {city}{reg}" if house else f"{street}, {city}{reg}")
    whole = _clean_geo_address(address, city)
    if norm(whole).strip(" ,") != city_n:     # «ТЦ …» мог обрезать адрес до одного города
        add(whole)
    if street and house:
        add(f"{street}, {city}{reg}")
    return out


def is_region_name(city_n):
    """«Ленинградская область», «Краснодарский край» — это регион, а не город."""
    return bool(re.search(r"област|край\b|республик|автономн|округ", city_n or ""))


def _geo_locality(a):
    """Населённый пункт из блока address (город / посёлок / деревня)."""
    return (a.get("city") or a.get("town") or a.get("village") or a.get("hamlet")
            or a.get("municipality") or "").strip()


_LOC_TEXT_RX = re.compile(r"(?i)(?<![а-яё])(?:г|город|пгт|пос|посёлок|поселок|п|дер|д|деревня|с|село)\.?\s+"
                          r"([а-яё][а-яё\-]{2,}(?:\s[а-яё][а-яё\-]{2,})?)")


def _geo_details(a):
    """Достаёт район/подрайон из блока address Nominatim."""
    d = (a.get("city_district") or a.get("borough") or a.get("district") or "")
    s = (a.get("suburb") or a.get("quarter") or a.get("neighbourhood")
         or a.get("residential") or a.get("city_block") or "")
    if not d and s and re.search(r"(?i)район|округ", s):
        d, s = s, ""
    return d, s


def _geo_nominatim_all(q):
    """-> список кандидатов [{d, s, disp, lat, lon}], [] если не найдено; исключение при сбое."""
    _geo_throttle()
    r = requests.get("https://nominatim.openstreetmap.org/search",
                     params={"q": q, "format": "jsonv2", "addressdetails": 1, "limit": 5,
                             "accept-language": "ru", "countrycodes": "ru"},
                     headers={"User-Agent": GEO_UA}, timeout=(8, 20))
    if r.status_code == 429 or r.status_code >= 500:
        raise RuntimeError(f"HTTP {r.status_code}")
    res = []
    for it in r.json() or []:
        d, s = _geo_details(it.get("address", {}))
        res.append({"d": d, "s": s, "disp": it.get("display_name", ""),
                    "lat": it.get("lat"), "lon": it.get("lon"), "loc": _geo_locality(it.get("address", {}))})
    return res


def _geo_nominatim_reverse(lat, lon, zoom):
    _geo_throttle()
    r = requests.get("https://nominatim.openstreetmap.org/reverse",
                     params={"lat": lat, "lon": lon, "format": "jsonv2", "addressdetails": 1,
                             "zoom": zoom, "accept-language": "ru"},
                     headers={"User-Agent": GEO_UA}, timeout=(8, 20))
    if r.status_code == 429 or r.status_code >= 500:
        raise RuntimeError(f"HTTP {r.status_code}")
    adr = (r.json() or {}).get("address", {})
    d, s = _geo_details(adr)
    return {"d": d, "s": s, "loc": _geo_locality(adr)}


def _geo_photon_all(q):
    r = requests.get("https://photon.komoot.io/api/", params={"q": q, "limit": 5, "lang": "default"},
                     headers={"User-Agent": GEO_UA}, timeout=(8, 20))
    if r.status_code == 429 or r.status_code >= 500:
        raise RuntimeError(f"HTTP {r.status_code}")
    res = []
    for f in r.json().get("features") or []:
        pr = f.get("properties", {})
        co = (f.get("geometry") or {}).get("coordinates") or [None, None]
        res.append({"d": pr.get("district") or "", "s": pr.get("locality") or "",
                    "disp": " ".join(str(pr.get(k, "")) for k in
                                     ("name", "street", "city", "county", "district", "state")),
                    "lat": co[1], "lon": co[0], "loc": pr.get("city") or ""})
    return res


def _geo_photon_reverse(lat, lon):
    r = requests.get("https://photon.komoot.io/reverse", params={"lat": lat, "lon": lon},
                     headers={"User-Agent": GEO_UA}, timeout=(8, 20))
    if r.status_code == 429 or r.status_code >= 500:
        raise RuntimeError(f"HTTP {r.status_code}")
    feats = r.json().get("features") or []
    pr = feats[0].get("properties", {}) if feats else {}
    return {"d": pr.get("district") or "", "s": pr.get("locality") or "", "loc": pr.get("city") or ""}


def geocode_district(address, city):
    # -> {"d","s"} (район найден или пустой, если не найден) либо None при сбое сети.
    # Порядок: несколько вариантов запроса (Nominatim, затем Photon); если адрес нашёлся,
    # но района в ответе нет — обратный геокодинг по координатам (разный масштаб).
    city_n = norm(city or "")
    variants = _geo_variants(address, city)
    any_ok = False
    hit = None          # первый кандидат нужного города (для обратного геокодинга)

    def city_ok(c):
        return (not city_n) or (not c.get("disp")) or city_n in norm(c["disp"]) \
            or city_n[:max(4, len(city_n) - 2)] in norm(c["disp"])

    def done(res, how):
        log(f"[районы] «{address[:70]}» -> {res.get('d')!r}/{res.get('s')!r} ({how})")
        return {"d": res.get("d", ""), "s": res.get("s", ""), "t": int(time.time()), "v": GEO_VER,
                "loc": res.get("loc") or (hit or {}).get("loc", "")}

    for fn in (_geo_nominatim_all, _geo_photon_all):
        for q in variants:
            try:
                cands = fn(q)
            except Exception as e:
                log(f"[районы] {fn.__name__} «{q}»: {type(e).__name__}: {e}")
                continue
            any_ok = True
            cands = [c for c in cands if city_ok(c)]
            for c in cands:
                if c["d"] or c["s"]:
                    return done(c, f"{fn.__name__}: {q}")
            if cands and hit is None and cands[0].get("lat") and cands[0].get("lon"):
                hit = cands[0]
        if hit:
            break       # адрес найден, но без района — дальше обратный геокодинг

    if hit:
        for zoom in (16, 14, 12):
            try:
                rv = _geo_nominatim_reverse(hit["lat"], hit["lon"], zoom)
            except Exception as e:
                log(f"[районы] reverse z{zoom}: {type(e).__name__}: {e}")
                continue
            if rv["d"] or rv["s"]:
                return done(rv, f"reverse z{zoom}")
        try:
            rv = _geo_photon_reverse(hit["lat"], hit["lon"])
            if rv["d"] or rv["s"]:
                return done(rv, "photon reverse")
        except Exception as e:
            log(f"[районы] photon reverse: {type(e).__name__}: {e}")
    if not any_ok:
        return None          # геокодеры не ответили — не запоминаем «не найдено»
    log(f"[районы] «{address[:70]}»: район не найден (запросы: {variants})")
    return {"d": "", "s": "", "t": int(time.time()), "v": GEO_VER, "loc": (hit or {}).get("loc", "")}


_NODIV_CACHE = (-1, frozenset())


def cities_without_districts():
    """Города, где геокодер адреса находит, но ни у одного не нашлось района: в картах (OpenStreetMap)
    у таких городов нет деления на районы (например, Майкоп). Нужно от 3 найденных адресов без района."""
    global _NODIV_CACHE
    if _NODIV_CACHE[0] == len(_DISTRICTS):
        return _NODIV_CACHE[1]
    st = {}
    for k, res in _DISTRICTS.items():
        if not isinstance(res, dict):
            continue
        c = k.split("|", 1)[0]
        a = st.setdefault(c, [0, 0])           # [адрес найден, а района нет; район есть]
        if res.get("d") or res.get("s"):
            a[1] += 1
        elif res.get("loc"):
            a[0] += 1
    out = frozenset(c for c, (nf, ok) in st.items() if ok == 0 and nf >= 3 and not is_region_name(c))
    _NODIV_CACHE = (len(_DISTRICTS), out)
    return out


def district_display(res):
    return ((res or {}).get("d") or (res or {}).get("s") or "").strip()


def district_short(res):
    d = district_display(res)
    return re.sub(r"(?i)\s*район\s*", " ", d).strip() if d else ""


_DISTRICTS = load_districts()


def network_diagnostics():
    # Измеряет по шагам, где теряется время: DNS -> соединение -> TLS -> первый ответ.
    log("[диагностика] ===== старт =====")
    if NET.get("effective"):
        ok_, dt_, msg_ = test_connection(NET["effective"], 10)
        log(f"[диагностика] через прокси {NET['effective']}: "
            f"{'РАБОТАЕТ' if ok_ else 'НЕ работает'} ({dt_:.1f} с) {msg_}")
    else:
        log("[диагностика] прокси не используется (прямое соединение)")
    slow_dns = bad_conn = slow_conn = False
    for host in ("sheets.googleapis.com", "oauth2.googleapis.com", "www.google.com"):
        t0 = time.monotonic()
        try:
            infos = socket.getaddrinfo(host, 443, type=socket.SOCK_STREAM)
        except Exception as e:
            log(f"[диагностика] {host}: DNS не отвечает: {e}")
            bad_conn = True
            continue
        dns = time.monotonic() - t0
        slow_dns = slow_dns or dns > 3
        log(f"[диагностика] {host}: DNS {dns:.2f} с, адресов: {len(infos)}")
        for fam, st, proto, _, addr in infos[:3]:
            label = "IPv6" if fam == socket.AF_INET6 else "IPv4"
            sock = None
            try:
                sock = socket.socket(fam, st, proto)
                sock.settimeout(8)
                t1 = time.monotonic()
                sock.connect(addr)
                t_conn = time.monotonic() - t1
                t2 = time.monotonic()
                sock = ssl.create_default_context().wrap_socket(sock, server_hostname=host)
                t_tls = time.monotonic() - t2
                t3 = time.monotonic()
                sock.sendall(f"GET / HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n".encode())
                sock.recv(1)
                t_rsp = time.monotonic() - t3
                slow_conn = slow_conn or max(t_conn, t_tls, t_rsp) > 3
                log(f"[диагностика] {host} {label} {addr[0]}: соединение {t_conn:.2f} с, "
                    f"TLS {t_tls:.2f} с, первый ответ {t_rsp:.2f} с")
            except Exception as e:
                bad_conn = True
                log(f"[диагностика] {host} {label} {addr[0]}: ОШИБКА {type(e).__name__}: {e}")
            finally:
                try:
                    if sock:
                        sock.close()
                except Exception:
                    pass
    if slow_dns:
        log("[диагностика] ВЫВОД: DNS отвечает медленно (>3 с) — это тормозит каждую загрузку")
    if bad_conn:
        log("[диагностика] ВЫВОД: часть адресов Google не отвечает (блокировка/маршрут/IPv6)")
    if slow_conn:
        log("[диагностика] ВЫВОД: соединение с Google медленное (>3 с на шаг) — проблема в сети/провайдере")
    if not (slow_dns or bad_conn or slow_conn):
        log("[диагностика] ВЫВОД: сеть до Google быстрая; значит тормозит сам ответ API "
            "(смотри время каждого листа выше)")
    log("[диагностика] ===== конец =====")


def parse_chts_level(s: str) -> int:
    # Достаёт номер уровня ЧТС из строки ('5', '4 уровень...', '2 уровень (надбавка 15%)').
    s = (s or "").strip()
    num = ""
    for ch in s:
        if ch.isdigit():
            num += ch
        elif num:
            break
    return int(num) if num else 0


# ------------------------- ссылка на объявление Авито -> улица -------------------------
AVITO_URL_RE = re.compile(r"(?i)(?:https?://)?(?:www\.|m\.)?avito\.ru/[^\s]*?\d{9,}[^\s]*")
AVITO_HEADERS = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
                   "Chrome/126.0.0.0 Safari/537.36"),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.5",
    "Upgrade-Insecure-Requests": "1",
}
# в описаниях на Авито часть кириллических букв заменена латинскими двойниками («Aдрec»)
_LAT2CYR = str.maketrans("AaBCcEeHKMOoPpTXxy", "АаВСсЕеНКМОоРрТХху")
_ADDR_TYPE_WORDS = {
    "ул", "улица", "пр", "пр-т", "просп", "проспект", "б", "бул", "бульвар", "пер", "переулок",
    "ш", "шоссе", "наб", "набережная", "пл", "площадь", "проезд", "пр-д", "тракт", "аллея",
    "мкр", "микрорайон", "д", "дом", "г", "город", "р-н", "район", "кв-л", "квартал"}


def fix_homoglyphs(text):
    def fix(m):
        w = m.group(0)
        if re.search(r"[А-Яа-яЁё]", w) and re.search(r"[A-Za-z]", w):
            return w.translate(_LAT2CYR)
        return w
    return re.sub(r"[A-Za-zА-Яа-яЁё]+", fix, text or "")


_ADDR_LABELS = (r"адрес(?:\s+(?:магазина|работы|тк|вакансии|объекта))?\s*[:：]|"
                r"место\s+работы\s*[:：]|где\s+работать\s*[:：]|по\s+адресу\s*[:：]?")
_STREET_TYPES = (r"ул\.?|улица|пр-т\.?|просп\.?|проспект|бул\.?|бульвар|пер\.?|переулок|"
                 r"ш\.?|шоссе|наб\.?|набережная|проезд|пр-д|тракт|мкр\.?|микрорайон")


def _street_fallback(t):
    # адрес без метки «Адрес:» — ищем «ул. Название, 12» или «Название ул., 12» в тексте
    m = re.search(r"(?i)(?<![А-Яа-яЁё])((?:%s)\s*[А-ЯЁA-Z0-9][^,\n\r;!?\u2600-\u27bf]{2,40}?"
                  r"(?:,?\s*(?:д\.?|дом)?\s*\d+[А-Яа-я]?(?:/\d+)?)?)(?=[\s,.;!?]|$)" % _STREET_TYPES, t)
    if m:
        return m.group(1).strip(" .,;")
    m = re.search(r"((?:[А-ЯЁ][а-яё\-]+\s+){1,2})(?:%s)\s*,?\s*(\d+[А-Яа-я]?(?:/\d+)?)" % _STREET_TYPES, t)
    return (m.group(0).strip(" .,;") if m else "")


def extract_addr(text):
    """Адрес магазина из текста вакансии: после «Адрес:» (и похожих меток), иначе — любая
    улица с номером дома в описании."""
    t = fix_homoglyphs(text)
    m = re.search(r"(?i)(?:%s)\s*([^\n\r\u2600-\u27bf\U0001F000-\U0001FAFF]{3,140})" % _ADDR_LABELS, t)
    if not m:
        return _street_fallback(t)
    return _clean_addr(m.group(1))


def _clean_addr(a):
    a = re.split(r"\s+(?:Ежедневн|Оплата|График|Доход|Обязанност|Условия)", a, maxsplit=1)[0]
    a = re.sub(r"\s+", " ", a).strip(" .;,—-\u00a0")
    a = re.sub(r"(\d+[А-Яа-я]?(?:/\d+)?)[.!?]\s+.*$", r"\1", a)      # «…, 19. Звоните» — конец предложения
    # «…, 120 Звоните сегодня» — хвост предложения после номера дома отрезаем
    a = re.sub(r"(\d+[А-Яа-я]?(?:/\d+)?)\s+[А-ЯЁ][а-яё]+(?:\s.*)?$", r"\1", a)
    return a


_ADDR_LABELS_ALL = (r"(?<![А-Яа-яЁё])(?:адрес(?:\s+(?:магазина|работы|тк|вакансии|объекта))?\s*(?:[:：]|\s[—–-]\s)|"
                    r"место\s+работы\s*(?:[:：]|\s[—–-]\s)|где\s+работать\s*[:：]|по\s+адресу\s*[:：]?)")
_STREET_RX1 = re.compile(r"(?i)(?<![А-Яа-яЁё])((?:%s)\s*[А-ЯЁA-Z0-9][^,\n\r;!?\u2600-\u27bf]{2,40}?"
                         r"(?:,?\s*(?:д\.?|дом)?\s*\d+[А-Яа-я]?(?:/\d+)?)?)(?=[\s,.;!?]|$)" % _STREET_TYPES)
_STREET_RX2 = re.compile(r"((?:[А-ЯЁ][а-яё\-]+\s+){1,2})(?:%s)\s*,?\s*(\d+[А-Яа-я]?(?:/\d+)?)" % _STREET_TYPES)


def extract_addrs(text):
    """ВСЕ адреса из вставленного текста объявления: адрес из описания (после «Адрес:» и т. п.)
    идёт первым, адрес из шапки объявления («расположение») — после него.
    -> [{"addr", "zone": "desc"|"top", "labeled": bool}], не больше 6."""
    t = fix_homoglyphs(text or "")
    n = len(t)
    m = re.search(r"(?im)^\s*описание\s*:?\s*$", t)
    split = m.end() if m else None

    def zone(pos):
        if split is not None:
            return "desc" if pos >= split else "top"
        return "top" if pos < min(700, n * 0.15) else "desc"
    found = []
    for m in re.finditer(r"(?i)" + _ADDR_LABELS_ALL + r"\s*([^\n\r\u2600-\u27bf\U0001F000-\U0001FAFF]{3,140})", t):
        a = _clean_addr(m.group(1))
        if a and "@" not in a and re.search(r"[А-Яа-яЁё]", a) and street_query(a):
            found.append((m.start(), a, zone(m.start()), True))
    for rx in (_STREET_RX1, _STREET_RX2):
        for m in rx.finditer(t):
            a = (m.group(0) if rx is _STREET_RX2 else m.group(1)).strip(" .,;")
            if a and street_query(a):
                found.append((m.start(), a, zone(m.start()), False))
    rank = lambda f: ({("desc", True): 0, ("desc", False): 1, ("top", True): 2, ("top", False): 3}[(f[2], f[3])], f[0])
    out, seen = [], set()
    for pos, a, z, lab in sorted(found, key=rank):
        key = norm(street_query(a)).strip()
        if not key or key in seen or any(norm(a) in norm(o["addr"]) for o in out):
            continue
        seen.add(key)
        out.append({"addr": a, "zone": z, "labeled": lab})
        if len(out) >= 6:
            break
    return out


def html_to_text(h):
    """HTML-описание -> текст: <br>, </p>, </li> становятся переносами строк."""
    import html as _html
    h = re.sub(r"(?i)<\s*br\s*/?>|</\s*(?:p|li|div|h\d)\s*>", "\n", h or "")
    return _html.unescape(re.sub(r"<[^>]+>", " ", h))


def parse_avito_html(t):
    """-> {desc_addr, avito_loc, city, title}. Сначала JSON-LD (чистый текст), затем видимый текст."""
    import html as _html
    res = {"desc_addr": "", "avito_loc": "", "city": "", "title": ""}
    for m in re.finditer(r'<script[^>]+application/ld\+json[^>]*>(.*?)</script>', t, re.S | re.I):
        try:
            data = json.loads(m.group(1))
        except Exception:
            continue
        for obj in (data if isinstance(data, list) else [data]):
            if not isinstance(obj, dict) or not (obj.get("@type") == "JobPosting" or "jobLocation" in obj):
                continue
            res["desc_addr"] = res["desc_addr"] or extract_addr(
                html_to_text(obj.get("description", "")))
            addr = ((obj.get("jobLocation") or {}).get("address") or {})
            res["avito_loc"] = res["avito_loc"] or addr.get("streetAddress", "")
            res["city"] = res["city"] or addr.get("addressLocality", "")
            res["title"] = res["title"] or obj.get("title", "")
    if not res["desc_addr"]:
        metas = " \n".join(_html.unescape(x) for x in re.findall(
            r'(?is)<meta[^>]+(?:name|property)=["\'](?:description|og:description)["\'][^>]*'
            r'content=["\']([^"\']+)["\']', t))
        body = re.sub(r"(?is)<(script|style|noscript)\b.*?</\1>", " ", t)
        body = _html.unescape(re.sub(r"<[^>]+>", " ", body))
        res["desc_addr"] = extract_addr(body) or extract_addr(metas)
    return res


_NOT_STREET_WORDS = {"д", "дом", "г", "город", "р-н", "район"}
_REGION_WORD = re.compile(r"(?i)област|(?<!\w)обл\.|край(?!\w)|республик|(?<!\w)респ\.|округ|"
                          r"(?<!\w)(?:рф|россия)(?!\w)|^\s*\d{6}\s*$")


def street_query(addr):
    """«г. Краснодар, ул. Восточный обход, 19» -> «Восточный обход»; «Доваторцев ул., 75А» -> «Доваторцев».
    Город, область, индекс и номер дома пропускаем — нужна именно улица."""
    parts = [re.sub(r"^\d{6}\s+", "", p.strip()) for p in (addr or "").split(",") if p.strip()]
    street_words = _ADDR_TYPE_WORDS - _NOT_STREET_WORDS

    def is_city(p):
        return bool(re.match(r"(?i)\s*(?:г\.?|город|гор\.)\s*\S", p))

    def is_house(p):
        return bool(re.fullmatch(r"(?i)\s*(?:д\.?|дом)?\s*\d+[а-яa-z]?(?:/\d+)?\s*", p))
    cand = [p for p in parts if not is_city(p) and not _REGION_WORD.search(p) and not is_house(p)]
    pick = ""
    for p in cand:      # часть с типом улицы (ул., пр-т, тракт…), иначе первая подходящая
        if any(w.strip(".").lower() in street_words for w in p.split()):
            pick = p
            break
    pick = pick or (cand[0] if cand else (parts[0] if parts else ""))
    pick = re.sub(r"(?i)\b(?:д|дом)\.?\s*\d\S*", " ", pick)
    words = [w for w in pick.split() if w.strip(".").lower() not in _ADDR_TYPE_WORDS]
    out = " ".join(words).strip(" .,")
    return out or pick.strip(" .,")


def house_query(addr):
    """«Восточный обход, 19» -> «19»; без дома -> ''."""
    parts = [p.strip() for p in (addr or "").split(",") if p.strip()]
    for p in parts[1:] + parts[:1]:
        m = re.search(r"(?i)(?:^|\s)(?:д\.?|дом)?\s*(\d+[а-яa-z]?(?:/\d+)?)\s*$", p)
        if m and not re.search(r"(?i)\d+\s*[-–]?\s*(?:й|я|е)\b", p):
            return m.group(1)
    return ""


AVITO_PROXIES = []        # свои прокси для Авито (из «Сеть»); пробуются по очереди при блокировке
_AVITO_GOOD = {"proxy": None}


def parse_proxy_list(text):
    out = []
    for x in re.split(r"[\s;,]+", text or ""):
        x = x.strip()
        if x:
            out.append(x if re.match(r"(?i)^(?:https?|socks5h?)://", x) else "http://" + x)
    return out


AVITO_MOBILE_HEADERS = dict(AVITO_HEADERS, **{
    "User-Agent": ("Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 (KHTML, like Gecko) "
                   "Chrome/126.0.0.0 Mobile Safari/537.36")})


def _avito_blocked(r):
    low = r.text[:200000].lower()
    return (r.status_code in (403, 429) or "проблема с ip" in low or "captcha" in low[:5000]
            or "доступ ограничен" in low[:5000] or "captcha" in (r.url or "").lower())


def fetch_avito(url):
    """Скачивает объявление и достаёт адрес. -> dict (ok, error, desc_addr, avito_loc, city, slug).
    Две попытки: обычный сайт и мобильная версия (m.avito.ru) — защита от роботов у них разная."""
    out = {"ok": False, "error": "", "desc_addr": "", "avito_loc": "", "city": "", "title": "",
           "slug": ""}
    if not re.match(r"(?i)https?://", url):
        url = "https://" + url
    m = re.search(r"(?i)avito\.ru/([^/?#]+)/", url)
    out["slug"] = m.group(1) if m else ""
    mobile = re.sub(r"(?i)//(?:www\.|m\.)?avito\.ru", "//m.avito.ru", url)
    attempts = [(url, AVITO_HEADERS)]
    if mobile != url:
        attempts.append((mobile, AVITO_MOBILE_HEADERS))
    err = ""
    # сначала как есть (или последний рабочий прокси), потом свои прокси по очереди
    routes = [None] + list(AVITO_PROXIES)
    good = _AVITO_GOOD["proxy"]
    if good in routes:
        routes.remove(good)
        routes.insert(0, good)
    tried = 0
    for u, hdr in attempts:
        for px in routes:
            tried += 1
            try:
                r = requests.get(u, headers=hdr, timeout=(8, 20), allow_redirects=True,
                                 proxies=({"http": px, "https": px} if px else None))
            except Exception as e:
                err = f"нет связи с Авито ({type(e).__name__}); проверьте «Сеть»"
                continue
            if _avito_blocked(r):
                err = f"Авито не отдал страницу (защита от роботов, код {r.status_code})"
                continue
            if r.status_code >= 400:
                err = f"Авито ответил кодом {r.status_code} — проверьте ссылку (объявление могло быть снято)"
                if r.status_code in (404, 410):
                    out["error"] = err
                    return out
                continue
            res = parse_avito_html(r.text)
            for k_ in ("desc_addr", "avito_loc", "city", "title"):
                out[k_] = out[k_] or res[k_]
            if out["desc_addr"] or out["avito_loc"]:
                _AVITO_GOOD["proxy"] = px
                out["ok"] = True
                out["error"] = ""
                return out
            err = "в объявлении не нашёл адрес"
    if AVITO_PROXIES and "защита" in err:
        err += f" (пробовал {tried} раз, в т.ч. свои прокси)"
    out["error"] = err
    return out


_TR = dict(zip("абвгдежзийклмнопрстуфхцчшщъыьэюя",
               ["a", "b", "v", "g", "d", "e", "zh", "z", "i", "y", "k", "l", "m", "n", "o", "p", "r",
                "s", "t", "u", "f", "h", "c", "ch", "sh", "sch", "", "y", "", "e", "yu", "ya"]))


def slug_to_city(slug, cities):
    """krasnodar -> «краснодар» среди известных городов (запасной вариант, если страница недоступна)."""
    import difflib
    sl = re.sub(r"[^a-z]", "", (slug or "").lower())
    if not sl:
        return ""
    best, score = "", 0.0
    for c in cities:
        tr = re.sub(r"[^a-z]", "", "".join(_TR.get(ch, ch) for ch in c.lower().replace("ё", "е")))
        sc = difflib.SequenceMatcher(None, sl, tr).ratio()
        if sc > score:
            best, score = c, sc
    return best if score >= 0.82 else ""


def normalize_tk(tip: str) -> str:
    # ГМ / СМ / МФ→СМ.
    t = norm(tip or "")
    # в тарифах «ЦП при ТК» и «ВИНГАРАЖИ», в вакансиях «ЦП» и «ВГ» — приводим к одному виду
    if re.search(r"(?<![а-я])цп(?![а-я])", t):
        return "ЦП"
    if t.startswith("винг") or t.strip() == "вг":
        return "ВГ"
    if "гм" in t:
        return "ГМ"
    if "мф" in t or "см" in t:
        return "СМ"
    return tip.strip().upper() if tip else ""


DELIVERY_TYPES = {"быстрая", "плановая", "плановая + быстрая", "быстрая + плановая"}


def annotate_cooper(records):
    """Размечает строки листа 'Купер тариф': rec['coop_city'], ['coop_role'], ['coop_type'].

    Колонки определяются по самим данным, а не по номерам:
      - тип доставки — колонка, где значения 'Быстрая' / 'Плановая' / 'Плановая + Быстрая';
      - роль — колонка со словами курьер / сборщик и т.п.;
      - город — колонка с заголовком 'Город', иначе самая разнообразная из оставшихся.
    Пустые ячейки (склеенные) заполняются последним значением сверху.
    """
    sheets = set(MODES["Купер"]["rates"])
    rows = [r for r in records if (r["book"], r["gid"]) in sheets]
    for r in rows:
        r["coop_city"] = r["coop_role"] = r["coop_type"] = None

    def is_int(c):
        return bool(re.fullmatch(r"[\d\s\u00a0]+", c))

    data = [r for r in rows
            if any(is_int(c.strip()) for c in r["cells"] if c.strip())]
    data_ids = {id(r) for r in data}

    # статистика по колонкам
    stats = {}
    for r in data:
        for i, c in enumerate(r["cells"][:10]):
            c = c.strip()
            if (c and re.search(r"[а-яёa-z]", c.lower())
                    and not re.fullmatch(r"[\d\s\u00a0.,]+", c)):
                d = stats.setdefault(i, {})
                k = norm(c)
                d[k] = d.get(k, 0) + 1

    type_col, best = None, 0
    for i, cnt in stats.items():
        hits = sum(n for k, n in cnt.items() if k in DELIVERY_TYPES)
        if hits > best:
            type_col, best = i, hits

    city_col = None
    for r in rows:
        for i, c in enumerate(r["cells"][:10]):
            if norm(c).strip() == "город":
                city_col = i
                break
        if city_col is not None:
            break
    if city_col == type_col:
        city_col = None

    role_pat = re.compile(r"курьер|сборщик|водител|пеш|вело")
    role_col, best = None, 0
    for i, cnt in stats.items():
        if i in (type_col, city_col):
            continue
        hits = sum(n for k, n in cnt.items() if role_pat.search(k))
        if hits > best:
            role_col, best = i, hits

    if city_col is None:
        cand = [(len(cnt), i) for i, cnt in stats.items()
                if i not in (type_col, role_col) and len(cnt) >= 5]
        if cand:
            city_col = max(cand)[1]

    def ok_city(c):
        return (bool(c) and not re.search(r"\d", c) and len(c) <= 40
                and norm(c) not in DELIVERY_TYPES and norm(c).strip() != "город"
                and re.search(r"[а-яёa-z]", c.lower()) is not None)

    last = {}
    for r in rows:
        if id(r) not in data_ids:
            continue
        cells = [c.strip() for c in r["cells"]]
        st = last.setdefault(r["gid"], {})

        def cell(i):
            return cells[i] if i is not None and i < len(cells) else ""

        city, role, typ = cell(city_col), cell(role_col), cell(type_col)
        if role_col is None:
            # запасной вариант: старая логика (роль в колонке 3 или 2)
            role = cells[3] if len(cells) > 3 else ""
            if not role or is_int(role) or role.lower() == "роль":
                role = cells[2] if len(cells) > 2 and not is_int(cells[2]) else ""
            if role and not re.search(r"[а-яёa-z]", role.lower()):
                role = ""
        if city_col is not None:
            if ok_city(city):
                st["city"] = city
            else:
                city = st.get("city", "")
        else:
            city = ""
        if role_col is not None:
            if role:
                st["role"] = role
            else:
                role = st.get("role", "")
        r["coop_city"] = city or None
        r["coop_role"] = role or None
        r["coop_type"] = typ or None

    log(f"Купер: колонки — город={city_col}, тип доставки={type_col}, роль={role_col}; "
        f"строк данных {len(data)}")
    for r in data[:4]:
        log(f"Купер: пример строки {r['row']}: город={r['coop_city']!r} "
            f"роль={r['coop_role']!r} тип={r['coop_type']!r} | {r['text'][:100]}")


_HDR_NORM = {}


def _hdr_norm(hdr):
    """Нормализованная шапка листа. У всех строк листа шапка — один и тот же список, считаем её раз
    (раньше каждая строка заново нормализовала все заголовки на каждый поиск колонки)."""
    e = _HDR_NORM.get(id(hdr))
    if e is None or e[0] is not hdr:
        if len(_HDR_NORM) > 300:
            _HDR_NORM.clear()
        e = (hdr, [norm(str(h)) for h in hdr])
        _HDR_NORM[id(hdr)] = e
    return e[1]


def _extract_vacancy_raw(rec):
    # Ключевые поля из листа потребности.
    sheet = rec["sheet"].lower()
    cells = rec["cells"]

    def by(i):
        return cells[i].strip() if i < len(cells) and cells[i].strip() else ""

    hdr_n = _hdr_norm(rec.get("header") or [])

    def hdr_idx(*words):
        # номер колонки по слову в шапке (устойчиво к сдвигу колонок)
        for i, hn in enumerate(hdr_n):
            if any(w in hn for w in words):
                return i
        return None

    def hdr_exact(*names):
        for i, hn in enumerate(hdr_n):
            if hn.strip() in names:
                return i
        return None

    def tk_num():
        i = hdr_exact("тк", "номер тк", "№ тк")
        v = by(i) if i is not None else ""
        if not v and by(0).replace(" ", "").isdigit():
            v = by(0)
        return v

    def division():
        i = hdr_idx("дивизион")
        return by(i) if i is not None else by(3)

    def pick(default, words=(), exact=()):
        # колонка по слову в шапке (устойчиво к вставке колонок), иначе — старый номер
        i = hdr_idx(*words) if words else None
        if i is None and exact:
            i = hdr_exact(*exact)
        return by(i if i is not None else default)

    if rec.get("book") == "Дом Лента":
        # Потребность: A=номер магазина, B=название, C=адрес, D=город,
        # E=должность, F=сколько нужно, G=актуальность, H=приоритет,
        # I=уровень, J=график, K=комментарий, L=контакт, M=почта/телеграм,
        # N=вид услуги, O=услуга
        return {
            "тк": by(0),
            "дивизион": "",
            "адрес": by(2),
            "город": by(3),
            "должность": by(4),
            "чтс": by(8),
            "чтс_num": parse_chts_level(by(8)),
            "тип_тк": "",
            "тип_тк_n": "",
            "график": by(9),
            "комментарий": by(10),
            "доп_инфо": by(11) + (" | " + by(12) if by(12) else ""),
            "статус": by(6),
            "колво": by(5),
            "возраст": by(7),
            "услуга": by(14),        # O — Услуга
            "вид_услуги": by(13),    # N — Вид услуги (Выкладка и т.п.)
            "контакт": by(11) + (" | " + by(12) if by(12) else ""),
        }

    if rec.get("gid") == 541221892 or "онлайн" in sheet:
        tip = by(2)
        return {
            "тк": tk_num(),
            "дивизион": (by(hdr_idx("дивизион")) if hdr_idx("дивизион") is not None else ""),
            "адрес": by(3),
            "город": by(4),
            "должность": by(7),
            "чтс": by(9),
            "чтс_num": parse_chts_level(by(9)),
            "тип_тк": tip,
            "тип_тк_n": normalize_tk(tip),
            "график": (by(10) + (" | " + by(11) if by(11) else "")).strip(" |"),
            "комментарий": by(hdr_idx("комментар")) if hdr_idx("комментар") is not None else "",
            "доп_инфо": by(6),      # G — Дополнительная информация (автоматически)
            "статус": pick(12, ("актуальн",), ("статус",)),
            "колво": pick(8, ("количеств",)),
            "возраст": pick(13, (), ("возраст",)),
            "услуга": "",
        }
    else:  # оффлайн
        tip = by(19)
        return {
            "тк": tk_num(),
            "дивизион": division(),
            "адрес": by(1),
            "город": by(2),
            "должность": by(5),
            "чтс": by(9),
            "чтс_num": parse_chts_level(by(9)),
            "тип_тк": tip,
            "тип_тк_n": normalize_tk(tip),
            "график": by(12),
            "комментарий": by(14 if hdr_idx("комментар") is None else hdr_idx("комментар")),
            "доп_инфо": (by(hdr_idx("дополнительн")) if hdr_idx("дополнительн") is not None
                         else (by(15) + (" | " + by(16) if by(16) else "")).strip(" |")),
            "статус": by(8),
            "колво": by(7),
            "возраст": by(13),
            "доп": by(10),
            "услуга": by(20),
            "юрлицо": by(hdr_idx("юр") if hdr_idx("юр") is not None else 18),
            "окей": is_okey_entity(by(hdr_idx("юр") if hdr_idx("юр") is not None else 18)),
        }


_EV_CACHE = {}


def _ev_entry(rec):
    """(rec, поля вакансии, нормализованные поля) — считается один раз на строку базы.
    Поиск по тысячам строк раньше заново разбирал каждую строку при каждом нажатии клавиши."""
    ent = _EV_CACHE.get(id(rec))
    if ent is None or ent[0] is not rec:
        k = _extract_vacancy_raw(rec)
        addr, city = norm(k.get("адрес", "")), norm(k.get("город", ""))
        job = norm(k.get("должность", ""))
        usl = norm(k.get("услуга", ""))
        n = {"addr": addr, "city": city, "job": job, "usl": usl,
             "usl_s": norm_svc(k.get("услуга", "")), "gk": f"{city}|{addr}",
             "addr_s": fold_homoglyphs(addr),
             "hay0": fold_homoglyphs(" ".join((addr, city, job, norm(k.get("тк", "")),
                                               norm(k.get("дивизион", "")), usl)).translate(_PUNCT_FIX)),
             "act": None}
        ent = (rec, k, n)
        _EV_CACHE[id(rec)] = ent
    return ent


def extract_vacancy(rec):
    # копия: вызывающие код может менять поля (self._key[...] = ...)
    return dict(_ev_entry(rec)[1])


def rec_active(rec):
    n = _ev_entry(rec)[2]
    if n["act"] is None:
        n["act"] = is_active_vacancy(rec)
    return n["act"]


def prewarm_cache(records):
    # в фоне прогреваем кэш, чтобы первый поиск не зависал
    try:
        for i, r in enumerate(records):
            _ev_entry(r)
            if i % 300 == 299:
                time.sleep(0.005)    # отдаём процессор окну, чтобы не лагало
    except Exception:
        pass


def is_okey_entity(name):
    # «ООО "ОКЕЙ"», «О'КЕЙ», «OKEY» -> True; «ООО "Лента"» -> False
    t = re.sub(r"[^а-яa-z0-9]", "", norm(name or ""))
    return "окей" in t or "okey" in t


# Маппинг должности оффлайн -> ключевые слова услуги в тарифах
OFFLINE_JOB_TO_SERVICE = [
    (["прилавк", "прилавок"], ["обслуживанию за прилавком", "за прилавком"]),
    (["столов", "повар", "мойщик", "помощник повара"], ["столовой"]),
    (["кассир", "касс"], ["кассового сервиса", "касс"]),
    (["уборщ", "дворник"], ["уборки"]),
    (["грузчик", "опрр", "погруз"], ["погрузке-разгрузке"]),
    (["ртз", "продавец", "универсал", "фасов", "подсобн", "пекар", "кондитер",
      "кулинар", "мясник", "прессов"],
     ["на производстве", "планограмм", "ценников", "прессовке"]),
]


def dim_color(fg, bg, k=0.4):
    """Приглушённый цвет: fg, смешанный с фоном bg на долю k (для строк неактуальных вакансий)."""
    try:
        a = [int(fg[i:i + 2], 16) for i in (1, 3, 5)]
        b = [int(bg[i:i + 2], 16) for i in (1, 3, 5)]
        return "#%02x%02x%02x" % tuple(round(x * (1 - k) + y * k) for x, y in zip(a, b))
    except Exception:
        return fg


def is_active_vacancy(rec):
    # Фильтр: не закрытые, не пустые, кол-во > 0.
    k = extract_vacancy(rec)
    status = norm(k.get("статус", ""))

    if rec.get("book") == "Дом Лента":
        # строка данных — только там, где в колонке A стоит номер магазина
        num = rec["cells"][0].strip() if rec["cells"] else ""
        if not num.isdigit():
            return False
        if "не актуальн" in status or "закрыт" in status:
            return False
        return "актуальн" in status
    qty = k.get("колво", "").strip()

    # количество 0 — людей не нужно, скрываем.
    # Количество пустое: ТК не сообщила, нужны ли ещё люди. Если вакансия явно «актуальна» — показываем
    # (записывать на неё можно); пустое количество без статуса «актуально» по-прежнему скрываем.
    if qty == "0":
        return False
    if not qty and not ("актуальн" in status and "не актуальн" not in status):
        return False

    sheet = rec["sheet"].lower()
    if rec.get("gid") == 1579328467 or "оффлайн" in sheet:
        # только "Актуально"
        if "не актуальн" in status or "актуальн" not in status:
            return False
    else:
        # онлайн: статус пустой или явно закрытый — скрываем
        if not status or "закрыт" in status or "не актуальн" in status:
            return False

    return True


class ScrollFrame(ttk.Frame):
    # Прокручиваемая область (страховка: если текста больше, чем влезает — появится полоса прокрутки)
    def __init__(self, parent, bg):
        super().__init__(parent)
        self.canvas = tk.Canvas(self, highlightthickness=0, bd=0, bg=bg)
        self.vsb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.inner = ttk.Frame(self.canvas)
        self._win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.canvas.configure(yscrollcommand=self.vsb.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.vsb.pack(side="right", fill="y")
        self.inner.bind("<Configure>",
                        lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>",
                         lambda e: self.canvas.itemconfigure(self._win, width=e.width))
        self.bind("<Enter>", lambda e: self.canvas.bind_all("<MouseWheel>", self._wheel))
        self.bind("<Leave>", lambda e: self.canvas.unbind_all("<MouseWheel>"))

    def _wheel(self, e):
        self.canvas.yview_scroll(int(-e.delta / 120), "units")


class App:
    def __init__(self, root):
        self.root = root
        self.records = []
        self.vacancies = []
        self.rates = []
        self.service = None
        self._after_id = None
        self.mode = tk.StringVar(value="Онлайн")
        self.current_vac = None
        self.current_rate = None
        self._key = {}
        # состояние загрузки / автообновления
        self._loading = False
        self._load_started = 0.0
        self._progress_text = ""
        self._next_refresh = time.monotonic() + AUTO_REFRESH_SEC
        self._last_ok = None
        self._last_error = ""
        self._notice = ""
        self._data_sig = None
        self._bar_on = False
        self._geo_lock = threading.Lock()
        self._geo_queue, self._geo_pending, self._geo_busy = [], set(), False
        self._from_cache = False
        self._cache_time = None
        self._diag_started = False

        # настройки (сохраняются в конфиг)
        self.only_active = tk.BooleanVar(value=True)
        self.show_inactive = tk.BooleanVar(value=False)      # неактуальные вакансии серым в конце списка
        self.inactive_color = tk.StringVar(value="")         # свой цвет неактуальных строк (пусто — серый по теме)
        self.topmost = tk.BooleanVar(value=False)
        self.theme_name = "Тёмная"
        # спец.фильтр: True — считать по спец-тарифу (ставка от администратора),
        # False — по обычной ставке из таблицы
        self.use_special = tk.BooleanVar(value=False)
        self.svc_filter_on = tk.BooleanVar(value=False)   # показывать фильтр «Услуга» в поиске
        # фильтры проектов (оффлайн): какие услуги разрешены
        self.svc_vars = {name: tk.BooleanVar(value=True) for name in OFFLINE_SERVICES}
        # таблица ставки для каждой услуги (галочка выключена -> считаем "Авто по ЧТС")
        self.svc_tables = {name: tk.StringVar(value=TABLE_ORIG) for name in OFFLINE_SERVICES}
        self.svc_tables[OTHER_SVC] = tk.StringVar(value=TABLE_AUTO)
        # сеть: auto — системный прокси Windows, manual — свой адрес, off — напрямую
        self.net_mode = tk.StringVar(value="auto")
        self.net_url = tk.StringVar(value="http://127.0.0.1:12334")
        self.net_ip = tk.StringVar(value="")        # свой IP для sheets.googleapis.com
        self.avito_px = tk.StringVar(value="")      # свои прокси для Авито (через пробел)
        self.refresh_min = tk.IntVar(value=5)      # 0 — только вручную
        self.ui_font = tk.IntVar(value=int(UI["font"] * 100))
        self.ui_pad = tk.StringVar(value="Компактные")
        self.key_gap_name = tk.StringVar(value="Плотно")
        self._win_geom, self._win_state, self._sash_ratio = "", "normal", None
        # метки «новое», автопроверка ставок, примерный доход
        self.new_marks = tk.BooleanVar(value=True)
        self.auto_audit = tk.BooleanVar(value=True)
        self.income_on = tk.BooleanVar(value=True)
        self.inc_shifts = tk.StringVar(value="15")
        self.inc_hours = tk.StringVar(value="12")
        self.inc_picks = tk.StringVar(value="100")
        self.inc_units = tk.StringVar(value="100")
        self.inc_orders = tk.StringVar(value="4.5")
        self.inc_km = tk.StringVar(value="4")
        # выплаты: строка в «Доп. инфо» (только Оффлайн)
        self.payout_on = tk.BooleanVar(value=True)
        self.payout_fast = tk.StringVar(value="на следующий день после отработанной смены")
        self.payout_slow = tk.StringVar(value="в течение 3 дней после отработанной смены")
        self.payout_any = tk.StringVar(value="на следующий день после отработанной смены — квалифицированные "
                                             "и неквалифицированные услуги, остальные услуги — в течение 3 дней")
        self.payout_online = tk.StringVar(value="в течение 3 дней после отработанной смены")
        self.payout_cooper = tk.StringVar(value="на следующий день после отработанной смены")
        self.payout_tail = tk.StringVar(value="либо раз в неделю, можно на карту 3-го лица, "
                                              "оформление самозанятости на вас")
        self._seen = load_seen()
        load_sheet_status()
        self._leads = load_leads()
        self._leads_view = False
        self._leads_trash = []
        self.leads_period = tk.StringVar(value="Сегодня")
        self.leads_project = tk.StringVar(value="")                  # проект для новых записей
        self.leads_proj_filter = tk.StringVar(value="Все проекты")   # фильтр списка
        self.update_source = tk.StringVar(value="")          # папка или ссылка с новой версией
        self.update_auto = tk.BooleanVar(value=True)
        self.upd_status = tk.StringVar(value="")
        self._update_ready = ""                              # версия, уже скачанная и ждущая перезапуска
        self._upd_busy = False
        self._upd_due = time.monotonic() + 45                # первая проверка через ~45 секунд
        self.tab_var = tk.StringVar(value="Онлайн")
        self._new_count = 0
        self._auto_audit = None
        self._audit_keys = None
        self._audit_manual = False
        self._audit_gen = 0
        self._geo_save_id = None
        self.win_preset = tk.StringVar(value="Среднее (640×860)")
        self._load_config()
        UI["font"] = max(0.5, min(1.5, self.ui_font.get() / 100))
        self._key_gap = KEYGAP_CHOICES.get(self.key_gap_name.get(), 0)
        if not self.update_source.get():                     # update_source.txt рядом с программой
            try:
                with open(os.path.join(APP_DIR, "update_source.txt"), encoding="utf-8-sig") as f_:
                    self.update_source.set(f_.readline().strip())
            except OSError:
                pass
        for var_ in (self.inc_shifts, self.inc_hours, self.inc_picks, self.inc_units,
                     self.inc_orders, self.inc_km):
            var_.trace_add("write", self._on_income_soon)
        for var_ in (self.payout_fast, self.payout_slow, self.payout_any, self.payout_tail,
                     self.payout_online, self.payout_cooper):
            var_.trace_add("write", self._on_payout_soon)
        UI["pad"] = PAD_CHOICES.get(self.ui_pad.get(), 0.55)

        root.title(APP_NAME)
        _w, _h = WIN_PRESETS.get(self.win_preset.get(), (640, 860))
        root.geometry(self._initial_geometry(_w, _h))
        self.theme_var = tk.StringVar(value=self.theme_name)
        self.t = apply_theme(root, self.theme_var.get())
        root.attributes("-topmost", self.topmost.get())
        root.columnconfigure(0, weight=1)

        # ----- верхняя панель (компактная) -----
        root.minsize(520, 600)
        root.columnconfigure(0, weight=1)
        root.rowconfigure(2, weight=1)      # вся высота — у блока со списками

        top = ttk.Frame(root, padding=(8, 6, 8, 0))
        top.grid(row=0, column=0, sticky="ew")
        top.columnconfigure(0, weight=1)

        # шапка: название + кнопки
        brand = ttk.Frame(top)
        brand.grid(row=0, column=0, sticky="ew")
        ttk.Label(brand, text=APP_NAME, style="Brand.TLabel").pack(side="left")
        # «Записи» — в верхней строке, отдельно от проектов (Онлайн, Оффлайн, Купер…)
        ttk.Radiobutton(brand, text="Записи", value="Записи", variable=self.tab_var,
                        style="Mode.Toolbutton", command=self._on_tab_click).pack(side="left", padx=(18, 0))
        self.btn_log = ttk.Button(brand, text="Журнал", style="Small.TButton",
                                  command=self.open_log)
        self.btn_log.pack(side="right")
        self.btn_net = ttk.Button(brand, text="Сеть", style="Small.TButton",
                                  command=self.open_network)
        self.btn_net.pack(side="right", padx=(0, 12))
        self.btn_settings = ttk.Button(brand, text="Настройки", style="Small.TButton",
                                       command=self.open_settings)
        self.btn_settings.pack(side="right", padx=(0, 12))
        self.btn_map = ttk.Button(brand, text="Карта Купер", style="Small.TButton",
                                  command=self.open_map)

        # режимы + «Обновить»
        row1 = ttk.Frame(top)
        row1.grid(row=1, column=0, sticky="ew", pady=(10, 0))
        row1.columnconfigure(1, weight=1)
        mode_fr = ttk.Frame(row1)
        mode_fr.grid(row=0, column=0, sticky="w")
        for m in ("Онлайн", "Оффлайн", "Купер", "Дом Лента", "Окей"):
            ttk.Radiobutton(mode_fr, text=m, value=m, variable=self.tab_var,
                            style="Mode.Toolbutton", command=self._on_tab_click).pack(
                side="left", padx=(0, 10))
        # если режим поменяли из кода — кнопки вкладок следуют за ним
        self.mode.trace_add("write", lambda *_: (None if self._leads_view
                                                 else self.tab_var.set(self.mode.get())))
        self.btn_reload = ttk.Button(row1, text="\u21bb  Обновить", style="Accent.TButton",
                                     command=lambda: self.reload(auto=False))
        self.btn_reload.grid(row=0, column=2, padx=(8, 0))

        # поиск
        self.query = tk.StringVar()
        sf = self.search_fr = ttk.Frame(top)
        sf.grid(row=2, column=0, sticky="ew", pady=(6, 0))
        sf.columnconfigure(0, weight=1)
        self.entry = ttk.Entry(sf, textvariable=self.query, font="AppSearch")
        self.entry.grid(row=0, column=0, sticky="ew", ipady=5)
        ttk.Button(sf, text="\u2715", width=3, style="Small.TButton",
                   command=self._clear_query).grid(row=0, column=1, padx=(6, 0))
        hint = ttk.Label(sf, text="Адрес, город или ссылка Авито — напр.: Красноярск 9 Мая", style="Hint.TLabel",
                         cursor="xterm")
        hint.bind("<Button-1>", lambda e: self.entry.focus_set())

        def _hint(*_):
            if self.query.get():
                hint.place_forget()
            else:
                hint.place(in_=self.entry, x=16, rely=0.5, anchor="w")
        self.query.trace_add("write", _hint)
        _hint()
        self.entry.bind("<KeyRelease>", self.on_key)
        self.entry.bind("<Escape>", lambda e: self.query.set("") or self.search_vacancies())
        self.entry.bind("<Return>", lambda e: (setattr(self, "_avito_failed", ""),
                                               self.search_vacancies()))
        self.entry.bind("<<Paste>>", self._paste_search)
        em = tk.Menu(root, tearoff=0)
        for lbl_, ev_ in (("Вырезать", "<<Cut>>"), ("Копировать", "<<Copy>>"),
                          ("Вставить", "<<Paste>>"), ("Выделить всё", "<<SelectAll>>")):
            em.add_command(label=lbl_, command=lambda ev=ev_: (self.entry.focus_set(),
                                                               self.entry.event_generate(ev)))
        self.entry.bind("<Button-3>", lambda e: em.tk_popup(e.x_root, e.y_root))
        root.bind_all("<Control-KeyPress>", self._on_ctrl_key)
        self.entry.focus_set()

        # ----- плашка состояния базы (тонкая) -----
        self.banner = ttk.Frame(top, style="Banner.TFrame", padding=(10, 4))
        self.banner.grid(row=3, column=0, sticky="ew", pady=(6, 0))
        self.banner.columnconfigure(1, weight=1)
        self.banner_lbl = ttk.Label(self.banner, text="", style="BannerBusy.TLabel")
        self.banner_lbl.grid(row=0, column=0, sticky="w")
        self.banner_info = ttk.Label(self.banner, text="", style="BannerMuted.TLabel")
        # клик по плашке с ошибкой открывает Журнал — там видно, какой лист и почему не загрузился
        for _w in (self.banner, self.banner_lbl, self.banner_info):
            _w.bind("<Button-1>", lambda e: self._banner_click())
        self.banner_info.configure(justify="right")
        self.banner_info.grid(row=0, column=1, sticky="e", padx=(12, 0))
        self.banner.bind("<Configure>", lambda e: self.banner_info.configure(
            wraplength=max(150, e.width - self.banner_lbl.winfo_reqwidth() - 50)))
        self.banner_bar = ttk.Progressbar(self.banner, mode="indeterminate",
                                          style="Banner.Horizontal.TProgressbar")
        self.banner_bar.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(5, 0))
        self.banner_bar.grid_remove()

        # ----- фильтры: должность / город / услуга -----
        filt = self.filt_fr = ttk.Frame(root, padding=(8, 6, 8, 0))
        filt.grid(row=1, column=0, sticky="ew")
        filt.columnconfigure(1, weight=1)
        filt.columnconfigure(3, weight=1)
        filt.columnconfigure(5, weight=1)

        self.f_job = tk.StringVar()
        self.f_city = tk.StringVar()
        self.f_service = tk.StringVar()
        self.f_job.trace_add("write", self._on_filter_soon)
        self.f_city.trace_add("write", self._on_filter_soon)
        self.f_service.trace_add("write", self._on_filter_soon)
        self.f_age = tk.StringVar()
        self.f_age.trace_add("write", self._on_filter_soon)
        self.f_dist = tk.StringVar()
        self.f_dist.trace_add("write", self._on_filter_soon)
        self._dist_city = ""

        ttk.Label(filt, text="Должность:").grid(row=0, column=0, sticky="w")
        self.cb_job = ttk.Combobox(filt, textvariable=self.f_job, width=10)
        self.cb_job.grid(row=0, column=1, sticky="ew", padx=(4, 8))
        ttk.Label(filt, text="Город:").grid(row=0, column=2, sticky="w")
        self.cb_city = ttk.Combobox(filt, textvariable=self.f_city, width=10)
        self.lbl_service = ttk.Label(filt, text="Услуга:")
        self.cb_service = ttk.Combobox(filt, textvariable=self.f_service, width=10,
                                       values=["(все услуги)"] + OFFLINE_SERVICES)
        self.cb_service.set("(все услуги)")
        # при клике в поле «(все услуги)» выделяем текст — можно сразу печатать
        self.cb_service.bind("<FocusIn>", lambda e: self.cb_service.after(
            10, lambda: self.cb_service.selection_range(0, "end")
            if self.f_service.get().startswith("(") else None))
        self.btn_reset = ttk.Button(filt, text="Сбросить", style="Small.TButton",
                                    command=self.reset_filters)
        self._layout_filters()
        # возраст: 16+ / 18+ / не указан
        ttk.Label(filt, text="Возраст:").grid(row=1, column=0, sticky="w", pady=(6, 0))
        self.cb_age = ttk.Combobox(filt, textvariable=self.f_age, width=12,
                                   values=["(любой)", "(не указан)", "16+", "18+"])
        self.cb_age.grid(row=1, column=1, sticky="ew", padx=(4, 8), pady=(6, 0))
        ttk.Label(filt, text="Район:").grid(row=1, column=2, sticky="w", pady=(6, 0))
        self.cb_dist = ttk.Combobox(filt, textvariable=self.f_dist, width=10,
                                    values=["(сначала выберите город)"])
        self.cb_dist.grid(row=1, column=3, columnspan=2, sticky="ew", padx=(4, 8), pady=(6, 0))
        self.lbl_geo = ttk.Label(filt, text="", style="Muted.TLabel", cursor="hand2")
        self.lbl_geo.grid(row=1, column=5, columnspan=2, sticky="w", pady=(6, 0))
        self.lbl_geo.bind("<Button-1>", self._geo_toggle_pause)      # клик — пауза / продолжить
        filt.bind("<Configure>", lambda e: self.lbl_geo.configure(wraplength=max(110, int(e.width * 0.28))))

        self._build_leads_view()

        # ----- три блока в одной панели: границы между ними можно тянуть мышью -----
        pw = self.pw = ttk.PanedWindow(root, orient="vertical")
        pw.grid(row=2, column=0, sticky="nsew", padx=8, pady=(8, 0))

        # 1. адреса / вакансии
        pane1 = self.pane1 = ttk.Frame(pw)
        pane1.columnconfigure(0, weight=1)
        pane1.rowconfigure(1, weight=1)
        ttk.Label(pane1, text="Адреса / вакансии", style="Section.TLabel").grid(
            row=0, column=0, sticky="w", pady=(0, 3))
        fr1 = ttk.Frame(pane1)
        fr1.grid(row=1, column=0, sticky="nsew")
        fr1.columnconfigure(0, weight=1)
        fr1.rowconfigure(0, weight=1)
        _c0 = tuple(c[0] for c in VAC_BASE_COLS)
        self.tree_vac = ttk.Treeview(fr1, columns=_c0, show="headings", selectmode="browse", height=5,
                                     style="Vac.Treeview")
        self.tree_vac.tag_configure("okey", foreground=self.t["okey"])
        self._apply_inactive_style()
        for col, title, _f, width, mn, _w in VAC_BASE_COLS:
            self.tree_vac.heading(col, text=title)
            self.tree_vac.column(col, width=width, minwidth=mn, stretch=False)
        self._vac_spec = list(VAC_BASE_COLS)
        self._vac_sig = _c0
        self.tree_vac.grid(row=0, column=0, sticky="nsew")
        sb1 = ttk.Scrollbar(fr1, orient="vertical", command=self.tree_vac.yview)
        sb1.grid(row=0, column=1, sticky="ns")
        self._attach_hscroll(fr1, self.tree_vac, sb1, "addr",
                             weights={c[0]: c[5] for c in VAC_BASE_COLS})
        self.tree_vac.bind("<<TreeviewSelect>>", self.on_vac_select)
        self.tree_vac.bind("<<TreeviewSelect>>", lambda e: self._vac_sel_style(), add="+")
        self.tree_vac.bind("<Double-1>", lambda e: self.open_vac())     # двойной клик — открыть таблицу
        # один клик по ячейке — выбирается столбец (рамка), Ctrl+C копирует его значение
        self._vac_col = None
        self._vac_box = [tk.Frame(self.tree_vac, bd=0, highlightthickness=0) for _ in range(4)]
        self._vac_box_last = None
        self.tree_vac.bind("<Button-1>", self._vac_click, add="+")
        self.tree_vac.bind("<Left>", lambda e: self._vac_shift_col(-1))
        self.tree_vac.bind("<Right>", lambda e: self._vac_shift_col(1))
        self._vac_mark_loop()
        self._set_vac_columns(self._mode())      # столбцы под текущую вкладку
        pw.add(pane1, weight=5)

        # Ставки и ключевые поля лежат в одном блоке без перетаскиваемого разделителя:
        # высота ставок = числу найденных строк, остальное место занимают ключевые поля.
        bottom = self.bottom = ttk.Frame(pw)
        bottom.columnconfigure(0, weight=1)
        bottom.rowconfigure(0, weight=0)
        bottom.rowconfigure(1, weight=1)

        # 2. ставки по городу (компактно, всегда на виду)
        pane2 = self.pane2 = ttk.Frame(bottom)
        pane2.grid(row=0, column=0, sticky="nsew")
        pane2.columnconfigure(0, weight=1)
        pane2.rowconfigure(1, weight=1)
        self.lbl_rates_title = ttk.Label(pane2, text="Ставки по городу выбранной вакансии",
                                         style="Section.TLabel")
        self.lbl_rates_title.grid(row=0, column=0, sticky="w", pady=(8, 3))
        fr2 = ttk.Frame(pane2)
        fr2.grid(row=1, column=0, sticky="nsew")
        fr2.columnconfigure(0, weight=1)
        fr2.rowconfigure(0, weight=1)
        self.tree_rate = ttk.Treeview(
            fr2, columns=("sheet", "svc", "info"),
            show="headings", selectmode="browse", height=1)
        self.tree_rate.heading("sheet", text="Таблица")
        self.tree_rate.heading("svc", text="Услуга")
        self.tree_rate.heading("info", text="Ставка / Условия")
        self.tree_rate.column("sheet", width=104, minwidth=60, stretch=False)
        self.tree_rate.column("svc", width=250, minwidth=90, stretch=False)
        self.tree_rate.column("info", width=600, minwidth=150, stretch=False)
        self.tree_rate.grid(row=0, column=0, sticky="nsew")
        sb2 = ttk.Scrollbar(fr2, orient="vertical", command=self.tree_rate.yview)
        # вертикальной полосы нет: высота таблицы всегда по числу найденных ставок
        # (она нужна только во вкладке «Купер», где это длинный список тарифов)
        self._rate_vsb = sb2
        self._attach_hscroll(fr2, self.tree_rate, sb2, "info")
        self.tree_rate.bind("<<TreeviewSelect>>", self.on_rate_select)
        self.tree_rate.bind("<Double-1>", lambda e: self.open_rate())

        # 3. ключевые поля (с прокруткой на случай очень длинного текста)
        pane3 = self.pane3 = ttk.Frame(bottom)
        pane3.grid(row=1, column=0, sticky="nsew")
        pane3.columnconfigure(0, weight=1)
        pane3.rowconfigure(1, weight=1)
        ttk.Label(pane3, text="Ключевые поля выбранной вакансии",
                  style="Section.TLabel").grid(row=0, column=0, sticky="w", pady=(8, 3))
        self.key_scroll = ScrollFrame(pane3, self.t["bg"])
        self.key_scroll.grid(row=1, column=0, sticky="nsew")
        key_fr = self.key_scroll.inner
        # слева — всё про адрес / магазин, справа — условия работы; график, комментарий
        # и доп. информация длинные — они идут ниже на всю ширину
        key_fr.columnconfigure(0, weight=1, uniform="kcol")
        key_fr.columnconfigure(2, weight=1, uniform="kcol")
        col_left = ttk.Frame(key_fr)
        col_left.grid(row=0, column=0, sticky="new")
        ttk.Separator(key_fr, orient="vertical").grid(row=0, column=1, sticky="ns", padx=5)
        col_right = ttk.Frame(key_fr)
        col_right.grid(row=0, column=2, sticky="new")
        col_wide = ttk.Frame(key_fr)
        col_wide.grid(row=1, column=0, columnspan=3, sticky="ew", pady=(4, 0))
        for fr_ in (col_left, col_right, col_wide):
            fr_.columnconfigure(1, weight=1)

        self.key_labels = {}
        self.key_titles = {}
        self._key_side = {}
        key_layout = [
            (col_left, "left", 10, [
                ("адрес", "Адрес"), ("город", "Город"), ("нп", "Нас.пункт"), ("район", "Район"),
                ("тк", "Номер ТК"), ("дивизион", "Дивизион"), ("тип_тк", "Тип ТК"),
                ("юрлицо", "Юр. лицо"), ("новое", "Новое")]),
            (col_right, "right", 14, [
                ("должность", "Должность"), ("услуга", "Услуга"), ("чтс", "Уровень ЧТС"),
                ("возраст", "Возраст"), ("колво", "Нужно людей"), ("ставка", "Ставка (авто)"),
                ("доход", "Доход/мес"), ("выплаты", "Выплаты"), ("ур_комм", "⚠ Ур. в комм.")]),
            (col_wide, "wide", 10, [
                ("график", "График"), ("комментарий", "Коммент."),
                ("доп_инфо", "Доп. инфо")]),
        ]
        gap0 = self._key_gap
        for parent_, side_, tw_, items_ in key_layout:
            for i, (key, title) in enumerate(items_):
                ttl = ttk.Label(parent_, text=title + ":", width=tw_, anchor="w",
                                style="KeyTitle.TLabel", cursor="hand2")
                ttl.grid(row=i, column=0, sticky="nw", padx=(2, 4), pady=gap0)
                lbl = ttk.Label(parent_, text="—", anchor="w", wraplength=200, justify="left",
                                style="KeyBold.TLabel" if key in ("адрес", "ставка") else "Key.TLabel",
                                cursor="hand2")
                lbl.grid(row=i, column=1, sticky="ew", pady=gap0)
                self.key_labels[key] = lbl
                self.key_titles[key] = ttl
                self._key_side[key] = side_
                # один щелчок по названию или значению — копирует это поле
                for wdg in (ttl, lbl):
                    wdg.bind("<Button-1>", lambda e, k_=key, t_=title: self._copy_field(k_, t_))
        self.key_scroll.canvas.bind("<Configure>", lambda e: self._rewrap_keys(e.width), add="+")
        pw.add(bottom, weight=5)

        # ----- кнопки копирования (в две строки — помещаются в любом окне) -----
        btns = ttk.Frame(root, padding=(8, 6, 8, 0))
        btns.grid(row=3, column=0, sticky="ew")
        for c in range(5):
            btns.columnconfigure(c, weight=1, uniform="cp")
        for c, (txt, key) in enumerate([("Адрес", "адрес"), ("Ставка", "ставка"),
                                        ("График", "график"), ("Коммент.", "комментарий"),
                                        ("Доп. инфо", "доп_инфо")]):
            ttk.Button(btns, text=txt, style="Small.TButton",
                       command=lambda k=key: self.copy(k)).grid(
                row=0, column=c, sticky="ew", padx=2)
        ttk.Button(btns, text="Копировать всё вместе", style="Accent.TButton",
                   command=self.copy_together).grid(
            row=1, column=0, columnspan=5, sticky="ew", padx=2, pady=(6, 0))
        self.status = ttk.Label(btns, text="", style="Muted.TLabel", wraplength=560,
                                justify="left")
        self.status.grid(row=2, column=0, columnspan=5, sticky="w", padx=2, pady=(6, 8))
        btns.bind("<Configure>", lambda e: self.status.configure(wraplength=max(200, e.width - 20)))

        # ----- масштаб шрифта вместе с размером окна -----
        self._scale = 1.0
        self._rescale_id = None
        root.bind("<Configure>", self._on_root_configure)

        self._apply_host_override()
        apply_network_settings(self.net_mode.get(), self.net_url.get())
        self._update_map_button()
        cached = load_cache()
        if cached:
            self.records, self._cache_time = cached
            self._data_sig = hash(tuple((r["gid"], r["row"], r["text"]) for r in self.records))
            self._from_cache = True
            log(f"Старт из кэша: {len(self.records)} записей от {self._cache_time}")
            self.on_mode_change()
        root.protocol("WM_DELETE_WINDOW", self._on_close)
        if self._win_state == "zoomed":
            root.after(150, lambda: root.state("zoomed"))
        root.after(600, self._restore_sash)
        self.reload()
        self.root.after(1000, self._tick)

    # ---------- конфиг ----------
    def _load_config(self):
        try:
            import json
            if os.path.exists(CONFIG_FILE):
                with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                    cfg = json.load(f)
                self.only_active.set(bool(cfg.get("only_active", True)))
                self.show_inactive.set(bool(cfg.get("show_inactive", False)))
                self.inactive_color.set(str(cfg.get("inactive_color", "") or ""))
                self.topmost.set(bool(cfg.get("topmost", False)))
                self.theme_name = cfg.get("theme", self.theme_name)
                self.use_special.set(bool(cfg.get("use_special", False)))
                self.svc_filter_on.set(bool(cfg.get("svc_filter", False)))
                if cfg.get("net_mode") in ("auto", "manual", "off"):
                    self.net_mode.set(cfg["net_mode"])
                if cfg.get("net_url"):
                    self.net_url.set(cfg["net_url"])
                self.net_ip.set(cfg.get("net_ip", "") or "")
                self.avito_px.set(cfg.get("avito_proxies", "") or "")
                AVITO_PROXIES[:] = parse_proxy_list(self.avito_px.get())
                if cfg.get("ui_font") in FONT_CHOICES:
                    self.ui_font.set(cfg["ui_font"])
                if cfg.get("ui_pad") in PAD_CHOICES:
                    self.ui_pad.set(cfg["ui_pad"])
                if cfg.get("key_gap") in KEYGAP_CHOICES:
                    self.key_gap_name.set(cfg["key_gap"])
                self.new_marks.set(bool(cfg.get("new_marks", True)))
                self.auto_audit.set(bool(cfg.get("auto_audit", True)))
                self.income_on.set(bool(cfg.get("income_on", True)))
                self.payout_on.set(bool(cfg.get("payout_on", True)))
                for nm_, var_ in (("payout_fast", self.payout_fast), ("payout_slow", self.payout_slow),
                                  ("payout_any", self.payout_any)):
                    if str(cfg.get(nm_) or "").strip():
                        var_.set(str(cfg[nm_]))
                for nm_, var_ in (("payout_online", self.payout_online), ("payout_cooper", self.payout_cooper)):
                    if str(cfg.get(nm_) or "").strip():
                        var_.set(str(cfg[nm_]))
                if "payout_tail" in cfg:
                    self.payout_tail.set(str(cfg.get("payout_tail") or ""))
                self.update_source.set(str(cfg.get("update_source") or ""))
                self.update_auto.set(bool(cfg.get("update_auto", True)))
                lp_ = cfg.get("leads_project") or ""
                self.leads_project.set(lp_ if lp_ in LEAD_PROJECTS else "")
                for nm_, var_ in (("inc_shifts", self.inc_shifts), ("inc_hours", self.inc_hours),
                                  ("inc_picks", self.inc_picks), ("inc_units", self.inc_units),
                                  ("inc_orders", self.inc_orders), ("inc_km", self.inc_km)):
                    if cfg.get(nm_) in (None, ""):
                        continue
                    if nm_ == "inc_orders" and str(cfg[nm_]).strip() in ("1.2", "1,2"):
                        continue          # старое значение по умолчанию — берём новое (4.5)
                    var_.set(str(cfg[nm_]))
                self._win_geom = str(cfg.get("win_geom") or "")
                self._win_state = "zoomed" if cfg.get("win_state") == "zoomed" else "normal"
                sr_ = cfg.get("sash")
                self._sash_ratio = float(sr_) if isinstance(sr_, (int, float)) and 0.05 < sr_ < 0.95 else None
                if cfg.get("win_preset") in WIN_PRESETS:
                    self.win_preset.set(cfg["win_preset"])
                if cfg.get("refresh_min") in (0, 5, 15, 30):
                    self.refresh_min.set(cfg["refresh_min"])
                saved_svc = cfg.get("offline_services", {})
                for name, var in self.svc_vars.items():
                    if name in saved_svc:
                        var.set(bool(saved_svc[name]))
                saved_tbl = cfg.get("service_tables", {})
                for name, var in self.svc_tables.items():
                    if saved_tbl.get(name) in TABLE_CHOICES:
                        var.set(saved_tbl[name])
        except Exception:
            pass

    def _save_config(self):
        self._capture_window()
        try:
            import json
            with open(CONFIG_FILE, "w", encoding="utf-8") as f:
                json.dump({
                    "only_active": self.only_active.get(),
                    "show_inactive": self.show_inactive.get(),
                    "inactive_color": self.inactive_color.get(),
                    "topmost": self.topmost.get(),
                    "theme": self.theme_var.get(),
                    "use_special": self.use_special.get(),
                    "svc_filter": self.svc_filter_on.get(),
                    "net_mode": self.net_mode.get(),
                    "net_url": self.net_url.get(),
                    "net_ip": self.net_ip.get(),
                    "avito_proxies": self.avito_px.get(),
                    "ui_font": self.ui_font.get(),
                    "ui_pad": self.ui_pad.get(),
                    "key_gap": self.key_gap_name.get(),
                    "new_marks": self.new_marks.get(),
                    "auto_audit": self.auto_audit.get(),
                    "income_on": self.income_on.get(),
                    "leads_project": self.leads_project.get(),
                    "update_source": self.update_source.get(), "update_auto": self.update_auto.get(),
                    "payout_on": self.payout_on.get(), "payout_fast": self.payout_fast.get(),
                    "payout_slow": self.payout_slow.get(), "payout_any": self.payout_any.get(),
                    "payout_tail": self.payout_tail.get(),
                    "payout_online": self.payout_online.get(), "payout_cooper": self.payout_cooper.get(),
                    "inc_shifts": self.inc_shifts.get(), "inc_hours": self.inc_hours.get(),
                    "inc_picks": self.inc_picks.get(), "inc_units": self.inc_units.get(),
                    "inc_orders": self.inc_orders.get(), "inc_km": self.inc_km.get(),
                    "win_geom": self._win_geom,
                    "win_state": self._win_state,
                    "sash": self._sash_ratio,
                    "win_preset": self.win_preset.get(),
                    "refresh_min": self.refresh_min.get(),
                    "offline_services": {k: v.get() for k, v in self.svc_vars.items()},
                    "service_tables": {k: v.get() for k, v in self.svc_tables.items()},
                }, f)
        except Exception:
            pass

    def _apply_host_override(self):
        # Свой IP для Google: программа подключается именно к нему (hosts править не нужно).
        HOST_OVERRIDES.clear()
        try:
            ov = parse_override(self.net_ip.get())
        except ValueError as e:
            log(f"Свой IP Google: неверный адрес ({e}) — игнорирую")
            ov = None
        if ov:
            for h in OVERRIDE_HOSTS:
                HOST_OVERRIDES[h] = ov
            _GOOD_IPS.clear()
            log(f"Сеть: {', '.join(OVERRIDE_HOSTS)} -> {ov[0]}:{ov[1]} (свой адрес)")

    def _layout_filters(self):
        """Фильтр «Услуга» показывается только если включён в настройках; иначе «Город» шире."""
        if self.svc_filter_on.get():
            self.cb_city.grid(row=0, column=3, columnspan=1, sticky="ew", padx=(4, 8))
            self.lbl_service.grid(row=0, column=4, sticky="w")
            self.cb_service.grid(row=0, column=5, sticky="ew", padx=(4, 8))
            self.btn_reset.grid(row=0, column=6, columnspan=1, sticky="e")
        else:
            self.lbl_service.grid_remove()
            self.cb_service.grid_remove()
            self.cb_city.grid(row=0, column=3, columnspan=2, sticky="ew", padx=(4, 8))
            self.btn_reset.grid(row=0, column=5, columnspan=2, sticky="e")
            if self.f_service.get() != "(все услуги)":
                self.f_service.set("(все услуги)")

    def on_svc_filter_toggle(self):
        self._save_config()
        self._layout_filters()
        self.search_vacancies()

    def _clear_query(self):
        self.query.set("")
        self.search_vacancies()
        self.entry.focus_set()

    def _set_vac_columns(self, mode):
        """Столбцы первой таблицы зависят от вкладки (Оффлайн / Онлайн получают доп. столбцы)."""
        spec = list(VAC_BASE_COLS) + list(VAC_EXTRA_COLS.get(mode, []))
        sig = tuple(c[0] for c in spec)
        if sig == getattr(self, "_vac_sig", None):
            return
        tree = self.tree_vac
        tree.delete(*tree.get_children())
        tree.configure(columns=sig, displaycolumns=sig)
        for col, title, _f, width, mn, _w in spec:
            tree.heading(col, text=title)
            tree.column(col, width=width, minwidth=mn, stretch=False)
        self._vac_sig, self._vac_spec = sig, spec
        self.VAC_COLS = {f"#{i + 1}": (c[1], c[2]) for i, c in enumerate(spec)}
        self._vac_col = None
        base, mins, weights, fit_all = tree._fitstate
        base.clear(), mins.clear(), weights.clear()
        for col, _t, _f, width, mn, wt in spec:
            base[col], mins[col], weights[col] = width, mn, wt
        self.root.after_idle(fit_all)

    # ---------- метки «новое» ----------
    def _new_ts(self, rec):
        """Когда вакансия появилась (если это было меньше суток назад), иначе 0."""
        if not self.new_marks.get():
            return 0
        m = VAC_SHEET_MODE.get((rec["book"], rec["gid"]))
        if not m:
            return 0
        try:
            _r, k, n = _ev_entry(rec)
        except Exception:
            return 0
        f = (self._seen.get(vac_key(m, k, n)) or {}).get("f") or 0
        return f if f and time.time() - f < NEW_TTL else 0

    def _vac_row_values_rec(self, rec, k):
        vals = list(self._vac_row_values(k))
        if self._new_ts(rec):
            for i, c in enumerate(self._vac_spec):
                if c[0] == "addr":
                    vals[i] = "● " + str(vals[i])
                    break
        return tuple(vals)

    def _refresh_new_marks(self):
        # метки гаснут сами через сутки — раз в несколько минут обновляем их в списке
        try:
            if not self.vacancies or self._mode() == "Купер":
                return
            col = next((c[0] for c in self._vac_spec if c[0] == "addr"), None)
            if col is None:
                return
            for i, rec in enumerate(self.vacancies):
                iid = str(i)
                if not self.tree_vac.exists(iid):
                    break
                k = extract_vacancy(rec)
                base = short_address(k.get("адрес", ""), k.get("город", ""))
                self.tree_vac.set(iid, col, ("● " if self._new_ts(rec) else "") + base)
        except tk.TclError:
            pass

    def on_new_marks_toggle(self):
        self._save_config()
        self.search_vacancies()
        self._render_banner()

    # ---------- примерный доход ----------
    def _num(self, var, default, lo=0.0, hi=1e6):
        try:
            v = float(str(var.get()).replace(",", ".").strip())
        except (ValueError, tk.TclError):
            return default
        return v if lo <= v <= hi else default

    def _income_text(self, inc, graph):
        if not inc or not self.income_on.get():
            return ""
        A = {"shifts": self._num(self.inc_shifts, 15.0, 1, 31),
             "hours": self._num(self.inc_hours, 12.0, 3, 14),
             "picks": self._num(self.inc_picks, 100.0, 0, 2000),
             "units": self._num(self.inc_units, 100.0, 0, 5000),
             "orders": self._num(self.inc_orders, 4.5, 0, 20),
             "km": self._num(self.inc_km, 4.0, 0, 100)}
        return estimate_income(inc, graph, A)

    def _payout_value(self):
        """Текст выплат (Оффлайн — по услуге, Онлайн — 3 дня, Купер — на следующий день): срок + «либо раз в неделю, 3-е лицо…».
        Квалифицированная/неквалифицированная услуга — на следующий день; другая — в течение 3 дней;
        услуга не указана — общая формулировка про оба случая."""
        mode = self._mode()
        if not self.payout_on.get() or mode not in ("Оффлайн", "Онлайн", "Купер"):
            return ""
        if mode == "Онлайн":                    # Онлайн: у всех в течение 3 дней
            txt = self.payout_online.get()
        elif mode == "Купер":                   # Купер: на следующий день
            txt = self.payout_cooper.get()
        else:
            if not self._key:
                return ""
            usl = norm(self._key.get("услуга") or "").strip(" —-")
            job = norm(self._key.get("должность") or "")
            if "за прилав" in usl or "за прилав" in job:   # «Продавец за прилавок» — тоже на следующий день
                txt = self.payout_fast.get()
            elif not usl:
                txt = self.payout_any.get()
            elif "квалифицированн" in usl:      # покрывает и «неквалифицированные»
                txt = self.payout_fast.get()
            else:
                txt = self.payout_slow.get()
        txt = (txt or "").strip()
        tail = (self.payout_tail.get() or "").strip()
        if txt and tail:
            txt = f"{txt}, {tail}"
        elif tail:
            txt = tail
        return txt

    def _payout_text(self):
        v = self._payout_value()
        return f"Выплаты: {v}" if v else ""

    def _on_payout_soon(self, *_):
        a = getattr(self, "_pay_after", None)
        if a:
            try:
                self.root.after_cancel(a)
            except Exception:
                pass
        self._pay_after = self.root.after(500, self.on_payout_change)

    def on_payout_change(self):
        self._pay_after = None
        self._save_config()
        if self._mode() == "Купер":
            self._cooper_card()
        elif self.current_vac is not None:
            self.on_vac_select()

    def _on_income_soon(self, *_):
        a = getattr(self, "_inc_after", None)
        if a:
            try:
                self.root.after_cancel(a)
            except Exception:
                pass
        self._inc_after = self.root.after(500, self.on_income_change)

    def on_income_change(self):
        self._inc_after = None
        self._save_config()
        if self.current_vac is not None and self._mode() != "Купер":
            self.on_vac_select()

    def on_auto_audit_toggle(self):
        self._save_config()
        if self.auto_audit.get():
            self._auto_audit_start(force=True)
        else:
            self._audit_gen += 1
            self._auto_audit = None
            self._render_banner()

    # ---------- автообновление ----------
    def pick_update_file(self):
        """Кнопка «Выбрать файл…»: ставит обновление из TVS_update.zip или sheets_search.py, который выбрал сам человек."""
        path = filedialog.askopenfilename(
            parent=self.root, title="Файл обновления (TVS_update.zip или sheets_search.py)",
            filetypes=[("Обновление", "*.zip *.py"), ("Все файлы", "*.*")])
        if not path:
            return
        allow = False
        if not load_update_pubkey():
            allow = messagebox.askyesno(
                "Обновления",
                "В этой версии программы нет ключа проверки подписи, поэтому файл нельзя проверить.\n\n"
                "Установить выбранный файл без проверки? Делайте так только со своим файлом.\n"
                "Новая версия уже будет содержать ключ, дальше обновления проверяются сами.",
                parent=self.root)
            if not allow:
                return
        self.check_update(manual=True, picked=path, allow_unsigned=allow)

    def check_update(self, manual=False, picked=None, allow_unsigned=False):
        if self._upd_busy:
            return
        self._upd_busy = True
        self.upd_status.set("Проверяю…")
        cfg_src = (self.update_source.get() or "").strip()

        drop = os.path.join(APP_DIR, "TVS_update.zip")        # файл, который положили в папку программы

        def work():
            use_drop = os.path.exists(drop) and not picked
            default_src = UPDATE_URL or ("gsheet:" + UPDATE_SHEET if UPDATE_SHEET else "")
            src = picked if picked else drop if use_drop else (cfg_src or os.environ.get("TVS_UPDATE_SOURCE", "") or default_src or find_update_source())
            if not src:
                res = ("err", f"папка «{UPDATE_FOLDER_NAME}» не найдена — укажите путь в настройках")
            else:
                data, sig, err = read_gsheet_source(src) if is_gsheet_source(src) else read_update_source(src)
                if data is None and allow_unsigned and picked and picked.lower().endswith(".py"):
                    try:                          # голый .py без подписи (подпись не проверяется — вы подтвердили)
                        with open(picked, "rb") as f_:
                            data, sig, err = f_.read(), b"", ""
                    except OSError as e_:
                        err = f"{type(e_).__name__}: {str(e_)[:80]}"
                res = ("err", err)
                if data is not None:
                    pub = load_update_pubkey()
                    if not pub and not allow_unsigned:
                        res = ("err", "в программе нет ключа проверки подписи — выберите файл кнопкой «Выбрать файл…» "
                                      "и подтвердите установку без проверки")
                    elif pub and not verify_signature(data, sig, pub):
                        res = ("err", "ПОДПИСЬ ОБНОВЛЕНИЯ НЕ СОВПАДАЕТ — файл не установлен (его мог подменить "
                                      "посторонний; обновляйте только через publish.py)")
                    else:
                        text = data.decode("utf-8-sig")
                        bad = validate_script(text)
                        if bad:
                            res = ("err", "в источнике неисправный файл — " + bad)
                        else:
                            rv = script_version(text)
                            if ((_version_key(rv) > _version_key(APP_VERSION) or (picked and rv != APP_VERSION))
                                    and rv != self._update_ready):
                                ok, msg = self._apply_update_file(data)
                                res = ("new", rv, ok, msg)
                            else:
                                res = ("same", rv)
            if use_drop and (res[0] in ("new", "same") or "ПОДПИСЬ" in res[1] or "неисправный" in res[1]):
                suffix = (".done" if res[0] == "new" and res[2] else ".old" if res[0] in ("new", "same")
                          else ".rejected")
                try:                                  # обработанный файл убираем, чтобы не проверять его снова
                    os.replace(drop, drop + suffix)
                except OSError:
                    pass
            try:
                self.root.after(0, lambda: self._update_done(res, manual))
            except Exception:
                pass
        threading.Thread(target=work, daemon=True).start()

    def _apply_update_file(self, data):
        path = UPDATE_APP_PATH
        if not path:
            return False, "программа запущена не через лаунчер — файл не заменяю"
        try:
            if os.path.exists(path):
                shutil.copy2(path, path[:-3] + ".prev.py")        # прошлая версия — на случай отката
            tmp = path + ".new"
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, path)
            return True, ""
        except Exception as e:
            return False, f"{type(e).__name__}: {str(e)[:80]}"

    def _update_done(self, res, manual):
        self._upd_busy = False
        kind = res[0]
        if kind == "err":
            self.upd_status.set("Не удалось проверить: " + res[1])
            log("Обновление: " + res[1])
            if manual:
                messagebox.showwarning("Обновления", "Не удалось проверить:\n" + res[1], parent=self.root)
        elif kind == "same":
            self.upd_status.set(f"Установлена последняя версия ({APP_VERSION}) · проверено {datetime.datetime.now():%H:%M}")
            if manual:
                messagebox.showinfo("Обновления", f"У вас последняя версия ({APP_VERSION}).", parent=self.root)
        else:
            _k, rv, ok, msg = res
            if ok:
                self._update_ready = rv
                self.upd_status.set(f"Версия {rv} скачана — перезапустите программу")
                log(f"Обновление: скачана версия {rv}")
                self._render_banner()
                self._ask_restart()
            else:
                self.upd_status.set(f"Доступна версия {rv}, но не установлена: {msg}")
                log(f"Обновление {rv} не установлено: {msg}")
                if manual:
                    messagebox.showinfo("Обновления", f"Доступна версия {rv}, но не установлена:\n{msg}",
                                        parent=self.root)

    def _ask_restart(self):
        if messagebox.askyesno("Обновление", f"Установлена версия {self._update_ready}.\nПерезапустить программу сейчас?",
                               parent=self.root):
            self.restart_app()

    def restart_app(self):
        try:
            self._save_config()
            args = [sys.executable] if getattr(sys, "frozen", False) else [sys.executable, os.path.abspath(sys.argv[0])]
            env = {k: v for k, v in os.environ.items() if not k.startswith("_PYI") and k != "_MEIPASS2"}
            env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
            subprocess.Popen(args, cwd=APP_DIR, env=env)
        except Exception:
            log("Не удалось перезапустить программу", exc=True)
            messagebox.showwarning("Перезапуск", "Не получилось перезапустить — закройте и откройте программу вручную.",
                                   parent=self.root)
            return
        self._on_close()

    def _banner_click(self):
        if getattr(self, "_last_error", ""):
            self.open_data_state()
            return
        if self._update_ready:
            self._ask_restart()
            return
        aa = self._auto_audit
        if aa and (aa["miss"] or aa["partial"]):
            self._show_report_window(aa["text"], "")

    # ---------- состояние данных ----------
    @staticmethod
    def _ago(ts):
        if not ts:
            return "никогда"
        d = max(0, int(time.time() - ts))
        if d < 90:
            return "только что"
        if d < 3600:
            return f"{d // 60} мин назад"
        if d < 86400:
            return f"{d // 3600} ч назад"
        return f"{d // 86400} дн назад"

    def _data_rows(self):
        usage = {}
        for mname, cfg_ in MODES.items():
            for sh in cfg_["vacancies"]:
                usage.setdefault(sh, []).append(f"{mname}: вакансии")
            for sh in cfg_["rates"]:
                usage.setdefault(sh, []).append(f"{mname}: ставки")
        order = {"error": 0, "stale": 1, "ok": 2}
        items = sorted(SHEET_STATUS.values(),
                       key=lambda x: (order.get(x.get("state"), 3), x.get("book", ""), x.get("title", "")))
        out = []
        for x in items:
            st = x.get("state")
            label = {"ok": "✓ загружен", "stale": "⚠ старые данные", "error": "✕ нет данных"}.get(st, "?")
            ts = x.get("ts") or 0
            when = (f"{datetime.datetime.fromtimestamp(ts):%d.%m %H:%M} ({self._ago(ts)})" if ts else "никогда")
            used = "; ".join(usage.get((x["book"], x["gid"]), [])) or "—"
            out.append((st, (label, x["book"], x["title"], x.get("rows", 0), when,
                             (f"{x.get('sec', 0):.1f}" if st == "ok" else "—"), used, x.get("why", ""))))
        return out

    def open_data_state(self):
        w = getattr(self, "_data_win", None)
        if w is not None and w.winfo_exists():
            w.lift()
            self._refresh_data_state()
            return
        w = self._data_win = tk.Toplevel(self.root)
        w.title("Состояние данных — " + APP_NAME)
        w.configure(bg=self.t["bg"])
        sw, sh = w.winfo_screenwidth(), w.winfo_screenheight()
        w.geometry(f"{min(1000, sw - 60)}x{min(520, sh - 120)}+40+50")
        w.minsize(640, 320)
        fr = ttk.Frame(w, padding=12)
        fr.pack(fill="both", expand=True)
        fr.columnconfigure(0, weight=1)
        fr.rowconfigure(1, weight=1)
        self._ds_head = ttk.Label(fr, text="", style="Section.TLabel", wraplength=940, justify="left")
        self._ds_head.grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))
        cols = ("state", "book", "sheet", "rows", "when", "sec", "used", "why")
        tr = self._ds_tree = ttk.Treeview(fr, columns=cols, show="headings", height=14)
        for cid, title, w_, st in (("state", "Состояние", 120, False), ("book", "Книга", 150, False),
                                   ("sheet", "Лист", 190, True), ("rows", "Строк", 55, False),
                                   ("when", "Обновлён", 150, False), ("sec", "Сек", 45, False),
                                   ("used", "Где используется", 210, True), ("why", "Причина", 240, True)):
            tr.heading(cid, text=title)
            tr.column(cid, width=w_, minwidth=40, stretch=st, anchor="w")
        tr.tag_configure("stale", foreground="#ffb347")
        tr.tag_configure("error", foreground=self.t["err"])
        vsb = ttk.Scrollbar(fr, orient="vertical", command=tr.yview)
        tr.configure(yscrollcommand=vsb.set)
        tr.grid(row=1, column=0, sticky="nsew")
        vsb.grid(row=1, column=1, sticky="ns")
        btns = ttk.Frame(fr)
        btns.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(10, 0))
        ttk.Button(btns, text="Обновить сейчас", style="Accent.TButton",
                   command=lambda: self.reload(auto=False)).pack(side="left")
        ttk.Button(btns, text="Журнал", command=self.open_log).pack(side="left", padx=(8, 0))
        ttk.Button(btns, text="Копировать отчёт", command=self._data_copy).pack(side="left", padx=(8, 0))
        ttk.Button(btns, text="Закрыть", command=w.destroy).pack(side="right")
        w.bind("<Escape>", lambda e: w.destroy())
        self._refresh_data_state()
        self._data_loop()

    def _data_loop(self):
        w = getattr(self, "_data_win", None)
        if w is None or not w.winfo_exists():
            return
        self._refresh_data_state()
        w.after(2000, self._data_loop)

    def _refresh_data_state(self):
        w = getattr(self, "_data_win", None)
        if w is None or not w.winfo_exists():
            return
        rows = self._data_rows()
        n_ok = sum(1 for st, _ in rows if st == "ok")
        n_old = sum(1 for st, _ in rows if st == "stale")
        n_bad = sum(1 for st, _ in rows if st == "error")
        if not rows:
            head = "Данные ещё не загружались."
        else:
            head = f"Листов: {len(rows)} · загружено: {n_ok} · из прошлой загрузки: {n_old} · нет данных: {n_bad}"
            if self._last_ok:
                head += f"\nПоследняя успешная загрузка: {self._last_ok:%d.%m %H:%M:%S} ({self._ago(self._last_ok.timestamp())})"
            if self._loading:
                head += "  ·  идёт обновление…"
            else:
                head += f"  ·  следующее обновление через {self._mmss(self._next_refresh - time.monotonic())}"
        if self._last_error:
            head = f"⚠ {self._last_error}\n" + head
        self._ds_head.config(text=head)
        tr = self._ds_tree
        sel = tr.selection()
        keep = tr.item(sel[0], "values")[1:3] if sel else None
        tr.delete(*tr.get_children())
        for i, (st, vals) in enumerate(rows):
            tr.insert("", "end", iid=f"S{i}", values=vals, tags=(st,) if st != "ok" else ())
            if keep and tuple(str(v) for v in vals[1:3]) == tuple(str(v) for v in keep):
                tr.selection_set(f"S{i}")

    def _data_copy(self):
        lines = [f"{v[0]}  {v[1]} / {v[2]} — строк {v[3]}, обновлён {v[4]}" + (f" — {v[7]}" if v[7] else "")
                 for _st, v in self._data_rows()]
        self.root.clipboard_clear()
        self.root.clipboard_append("\n".join(lines))
        self.root.update_idletasks()

    # ---------- вкладка «Записи» ----------
    def _on_tab_click(self):
        t = self.tab_var.get()
        if t == "Записи":
            self._show_leads(True)
            return
        was_leads = self._leads_view
        if was_leads:
            self._show_leads(False)
        if t != self.mode.get():
            self.mode.set(t)
            self.on_mode_change()
        elif was_leads:
            self.entry.focus_set()

    def _show_leads(self, on):
        self._leads_view = on
        if on:
            self.search_fr.grid_remove()
            self.filt_fr.grid_remove()
            self.pw.grid_remove()
            self.leads_fr.grid(row=2, column=0, sticky="nsew", padx=8, pady=(8, 8))
            self._leads_refresh()
            self.leads_in.focus_set()
        else:
            self.leads_fr.grid_remove()
            self.search_fr.grid()
            self.filt_fr.grid()
            self.pw.grid()

    def _build_leads_view(self):
        t = self.t
        fr = self.leads_fr = ttk.Frame(self.root)
        fr.columnconfigure(0, weight=1)
        fr.rowconfigure(3, weight=1)

        head = ttk.Frame(fr)
        head.grid(row=0, column=0, sticky="ew")
        head.columnconfigure(1, weight=1)
        ttk.Label(head, text="Записанные кандидаты", style="Section.TLabel").grid(row=0, column=0, sticky="w")
        self.leads_counts = ttk.Label(head, text="", style="Muted.TLabel", justify="right")
        self.leads_counts.grid(row=0, column=1, sticky="e")

        inp = ttk.Frame(fr)
        inp.grid(row=1, column=0, sticky="ew", pady=(6, 0))
        inp.columnconfigure(0, weight=1)
        pr = ttk.Frame(inp)
        pr.grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 4))
        ttk.Label(pr, text="Проект:").pack(side="left")
        cbp = ttk.Combobox(pr, textvariable=self.leads_project, values=LEAD_PROJECTS,
                           state="readonly", width=16)
        cbp.pack(side="left", padx=(6, 0))
        cbp.bind("<<ComboboxSelected>>", lambda e: (self._save_config(), self.leads_in.focus_set()))
        self.leads_in = tk.Text(inp, height=3, wrap="word", bg=t["field"], fg=t["fg"], relief="flat",
                                insertbackground=t["fg"], padx=8, pady=6, font="AppSearch")
        self.leads_in.grid(row=1, column=0, sticky="ew")
        ttk.Button(inp, text="Добавить", style="Accent.TButton",
                   command=self._leads_add_from_input).grid(row=1, column=1, sticky="ns", padx=(8, 0))
        ttk.Label(fr, text="Выберите проект и вставьте ссылку (или несколько) на лида — запись "
                           "добавится сама. Дубли не добавляются.", style="Muted.TLabel", wraplength=560).grid(
            row=2, column=0, sticky="w", pady=(4, 6))
        # вставка = сразу запись; Enter тоже добавляет, Shift+Enter — новая строка
        self.leads_in.bind("<<Paste>>", lambda e: self.root.after(60, self._leads_add_from_input))
        self.leads_in.bind("<Return>", lambda e: (self._leads_add_from_input(), "break")[1])
        self.leads_in.bind("<Shift-Return>", lambda e: None)
        pm = tk.Menu(self.root, tearoff=0)
        pm.add_command(label="Вставить", command=lambda: (self.leads_in.focus_set(),
                                                          self.leads_in.event_generate("<<Paste>>")))
        self.leads_in.bind("<Button-3>", lambda e: pm.tk_popup(e.x_root, e.y_root))

        mid = ttk.Frame(fr)
        mid.grid(row=3, column=0, sticky="nsew")
        mid.columnconfigure(0, weight=1)
        mid.rowconfigure(2, weight=1)
        bar = ttk.Frame(mid)
        bar.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 4))
        ttk.Label(bar, text="Период:").pack(side="left")
        cb = ttk.Combobox(bar, textvariable=self.leads_period, state="readonly", width=12,
                          values=["Сегодня", "Вчера", "7 дней", "Этот месяц", "Всё"])
        cb.pack(side="left", padx=(6, 0))
        cb.bind("<<ComboboxSelected>>", lambda e: self._leads_refresh())
        ttk.Label(bar, text="Проект:").pack(side="left", padx=(14, 0))
        cbf = ttk.Combobox(bar, textvariable=self.leads_proj_filter, state="readonly", width=14,
                           values=["Все проекты"] + LEAD_PROJECTS + ["Без проекта"])
        cbf.pack(side="left", padx=(6, 0))
        cbf.bind("<<ComboboxSelected>>", lambda e: self._leads_refresh())
        self.leads_proj_counts = ttk.Label(mid, text="", style="Muted.TLabel", wraplength=560, justify="left")
        self.leads_proj_counts.grid(row=1, column=0, columnspan=2, sticky="w", pady=(0, 4))
        self.leads_tree = ttk.Treeview(mid, columns=("time", "proj", "lead", "note", "url"), show="headings",
                                       selectmode="extended", height=10)
        for cid, title, w_, st in (("time", "Дата и время", 100, False), ("proj", "Проект", 105, False),
                                   ("lead", "Лид", 80, False),
                                   ("note", "Заметка", 130, True), ("url", "Ссылка", 240, True)):
            self.leads_tree.heading(cid, text=title)
            self.leads_tree.column(cid, width=w_, minwidth=60, stretch=st, anchor="w")
        vsb = ttk.Scrollbar(mid, orient="vertical", command=self.leads_tree.yview)
        self.leads_tree.configure(yscrollcommand=vsb.set)
        self.leads_tree.grid(row=2, column=0, sticky="nsew")
        vsb.grid(row=2, column=1, sticky="ns")
        self.leads_tree.bind("<Double-1>", lambda e: self._leads_open())
        self.leads_tree.bind("<Delete>", lambda e: self._leads_delete())
        self.leads_tree.bind("<Control-z>", lambda e: self._leads_undo())
        menu = tk.Menu(self.root, tearoff=0)
        for lbl_, cmd_ in (("Открыть ссылку", self._leads_open), ("Копировать ссылки", self._leads_copy_links),
                           ("Заметка…", self._leads_edit_note)):
            menu.add_command(label=lbl_, command=cmd_)
        sub = tk.Menu(menu, tearoff=0)
        for pn_ in LEAD_PROJECTS:
            sub.add_command(label=pn_, command=lambda pn_=pn_: self._leads_set_project(pn_))
        sub.add_separator()
        sub.add_command(label="Без проекта", command=lambda: self._leads_set_project(""))
        menu.add_cascade(label="Проект", menu=sub)
        menu.add_command(label="Удалить", command=self._leads_delete)
        self.leads_tree.bind("<Button-3>", lambda e: (self._leads_pick_under(e), menu.tk_popup(e.x_root, e.y_root)))

        btns = ttk.Frame(fr)
        btns.grid(row=4, column=0, sticky="ew", pady=(8, 0))
        for txt_, cmd_ in (("Открыть", self._leads_open), ("Копировать", self._leads_copy_links),
                           ("Заметка", self._leads_edit_note)):
            ttk.Button(btns, text=txt_, command=cmd_).pack(side="left", padx=(0, 6))
        self._leads_proj_btn = ttk.Button(btns, text="Проект ▾",
                                          command=lambda: self._leads_project_menu(self._leads_proj_btn))
        self._leads_proj_btn.pack(side="left", padx=(0, 6))
        for txt_, cmd_ in (("Удалить", self._leads_delete), ("В Excel", self._leads_export)):
            ttk.Button(btns, text=txt_, command=cmd_).pack(side="left", padx=(0, 6))
        self.leads_status = ttk.Label(fr, text="", style="Muted.TLabel", wraplength=560)
        self.leads_status.grid(row=5, column=0, sticky="w", pady=(6, 0))

    def _leads_say(self, text):
        self.leads_status.config(text=text)

    def _leads_pick_under(self, e):
        iid = self.leads_tree.identify_row(e.y)
        if iid and iid not in self.leads_tree.selection():
            self.leads_tree.selection_set(iid)

    def _leads_bounds(self):
        now = datetime.datetime.now()
        d0 = now.replace(hour=0, minute=0, second=0, microsecond=0)
        return {"today": d0.timestamp(), "yest": (d0 - datetime.timedelta(days=1)).timestamp(),
                "week": (d0 - datetime.timedelta(days=6)).timestamp(),
                "month": d0.replace(day=1).timestamp()}

    def _leads_in_period(self, items):
        b, per = self._leads_bounds(), self.leads_period.get()
        if per == "Сегодня":
            return [x for x in items if x["ts"] >= b["today"]]
        if per == "Вчера":
            return [x for x in items if b["yest"] <= x["ts"] < b["today"]]
        if per == "7 дней":
            return [x for x in items if x["ts"] >= b["week"]]
        if per == "Этот месяц":
            return [x for x in items if x["ts"] >= b["month"]]
        return list(items)

    def _leads_filtered(self, items):
        its = self._leads_in_period(items)
        f = self.leads_proj_filter.get()
        if not f or f == "Все проекты":
            return its
        if f == "Без проекта":
            return [x for x in its if not x.get("project")]
        return [x for x in its if x.get("project") == f]

    def _leads_project_menu(self, widget):
        m = tk.Menu(self.root, tearoff=0)
        for pn in LEAD_PROJECTS:
            m.add_command(label=pn, command=lambda pn=pn: self._leads_set_project(pn))
        m.add_separator()
        m.add_command(label="Без проекта", command=lambda: self._leads_set_project(""))
        m.tk_popup(widget.winfo_rootx(), widget.winfo_rooty() + widget.winfo_height())

    def _leads_set_project(self, name):
        items = self._leads_selected()
        if not items:
            self._leads_say("Сначала выберите записи, которым нужно сменить проект.")
            return
        for x in items:
            x["project"] = name
        save_leads(self._leads)
        self._leads_refresh(select=[x["url"] for x in items])
        self._leads_say(f"✓ Проект «{name or 'без проекта'}»: записей {len(items)}")

    def _leads_refresh(self, select=None):
        items = sorted(self._leads, key=lambda x: x["ts"], reverse=True)
        b = self._leads_bounds()
        n = lambda f: sum(1 for x in items if f(x["ts"]))
        self.leads_counts.config(text=f"сегодня {n(lambda t: t >= b['today'])} · вчера "
                                      f"{n(lambda t: b['yest'] <= t < b['today'])} · 7 дней "
                                      f"{n(lambda t: t >= b['week'])} · месяц {n(lambda t: t >= b['month'])} "
                                      f"· всего {len(items)}")
        tr = self.leads_tree
        tr.delete(*tr.get_children())
        period_items = self._leads_in_period(items)
        shown = self._leads_filtered(items)
        # сколько записей по каждому проекту за выбранный период
        cnt = {}
        for x in period_items:
            cnt[x.get("project") or ""] = cnt.get(x.get("project") or "", 0) + 1
        names = [p for p in LEAD_PROJECTS if cnt.get(p)] + [p for p in cnt if p and p not in LEAD_PROJECTS]
        parts = [f"{p} {cnt[p]}" for p in names] + ([f"без проекта {cnt['']}"] if cnt.get("") else [])
        self.leads_proj_counts.config(text=("По проектам: " + " · ".join(parts)) if parts else "")
        want = {select} if isinstance(select, str) else set(select or [])
        self._leads_map, sel_iids = {}, []
        for i, x in enumerate(shown):
            dt = datetime.datetime.fromtimestamp(x["ts"])
            iid = f"L{i}"
            self._leads_map[iid] = x
            tr.insert("", "end", iid=iid, values=(f"{dt:%d.%m %H:%M}", x.get("project") or "—",
                                                    x.get("id") or "—", x.get("note", ""), x["url"]))
            if x["url"] in want:
                sel_iids.append(iid)
        if sel_iids:
            tr.selection_set(sel_iids)
            tr.see(sel_iids[0])
        if not self._leads:
            self._leads_say("Пока пусто. Выберите проект и вставьте ссылку на лида в поле выше.")
        elif not shown:
            self._leads_say("За этот период и проект записей нет.")

    def _leads_add_from_input(self):
        raw = self.leads_in.get("1.0", "end")
        links = extract_links(raw)
        if not links:
            if raw.strip():
                self._leads_say("Ссылок не нашёл — вставьте ссылку на лида (https://…).")
            return
        known = {lead_key(x["url"]): x for x in self._leads}
        added, dups, last = 0, [], None
        now = time.time()
        for u in links:
            k = lead_key(u)
            if k in known:
                dups.append(known[k])
                continue
            item = {"id": lead_id(u), "url": u, "ts": now + added * 0.001, "note": "",
                    "project": self.leads_project.get()}
            self._leads.append(item)
            known[k] = item
            added += 1
            last = item
        if added and not save_leads(self._leads):
            self._leads_say("⚠ Записи добавлены, но файл сохранить не удалось (см. Журнал).")
        self.leads_in.delete("1.0", "end")
        if added and self.leads_period.get() not in ("Сегодня", "7 дней", "Этот месяц", "Всё"):
            self.leads_period.set("Сегодня")
        fl = self.leads_proj_filter.get()
        if added and fl not in ("", "Все проекты") and fl != (self.leads_project.get() or "Без проекта"):
            self.leads_proj_filter.set("Все проекты")          # новая запись не должна пропасть из списка
        sel = (last or (dups[0] if dups else None) or {}).get("url")
        if dups and not added and self.leads_period.get() != "Всё":
            d0 = dups[0]
            if d0 not in self._leads_in_period([d0]):
                self.leads_period.set("Всё")
        self._leads_refresh(select=sel)
        proj = self.leads_project.get()
        msg = (f"✓ Добавлено: {added} ({proj})" if proj else f"✓ Добавлено: {added} · ⚠ проект не выбран "
               f"(выберите в списке «Проект» и поменяйте у записей кнопкой «Проект ▾»)") if added else ""
        if dups:
            d = datetime.datetime.fromtimestamp(dups[0]["ts"])
            msg += (" · " if msg else "") + (f"уже записан {d:%d.%m в %H:%M}" if len(dups) == 1
                                             else f"дублей пропущено: {len(dups)}")
        self._leads_say(msg)

    def _leads_selected(self):
        m = getattr(self, "_leads_map", {})
        return [m[i] for i in self.leads_tree.selection() if i in m]

    def _leads_open(self):
        for x in self._leads_selected()[:5]:
            try:
                webbrowser.open(x["url"])
            except Exception:
                log("Не удалось открыть ссылку", exc=True)

    def _leads_copy_links(self):
        items = self._leads_selected()
        if not items:                        # ничего не выбрано — копируем всё, что видно в списке
            m = getattr(self, "_leads_map", {})
            items = [m[i] for i in self.leads_tree.get_children() if i in m]
        if not items:
            self._leads_say("Нечего копировать.")
            return
        self.root.clipboard_clear()
        self.root.clipboard_append("\n".join(x["url"] for x in items))
        self.root.update_idletasks()
        self._leads_say(f"✓ Скопировано ссылок: {len(items)}")

    def _leads_edit_note(self):
        items = self._leads_selected()
        if not items:
            self._leads_say("Выберите запись.")
            return
        x = items[0]
        w = tk.Toplevel(self.root)
        w.title("Заметка")
        w.configure(bg=self.t["bg"])
        w.transient(self.root)
        w.resizable(False, False)
        fr = ttk.Frame(w, padding=14)
        fr.pack(fill="both", expand=True)
        ttk.Label(fr, text=f"Лид {x.get('id') or ''}: заметка (имя, ТК, что договорились)").pack(anchor="w")
        var = tk.StringVar(value=x.get("note", ""))
        ent = ttk.Entry(fr, textvariable=var, width=52)
        ent.pack(fill="x", pady=(6, 10))

        def ok(_e=None):
            x["note"] = var.get().strip()
            save_leads(self._leads)
            w.destroy()
            self._leads_refresh(select=x["url"])
        ttk.Button(fr, text="Сохранить", style="Accent.TButton", command=ok).pack(side="right")
        ent.bind("<Return>", ok)
        w.bind("<Escape>", lambda e: w.destroy())
        w.geometry(f"+{self.root.winfo_rootx() + 40}+{self.root.winfo_rooty() + 120}")
        ent.focus_set()
        ent.select_range(0, "end")
        w.grab_set()

    def _leads_delete(self):
        items = self._leads_selected()
        if not items:
            return
        if len(items) > 1 and not messagebox.askyesno(
                "Удалить записи", f"Удалить выбранные записи: {len(items)}?", parent=self.root):
            return
        gone = {x["url"] for x in items}
        self._leads_trash = list(items)
        self._leads = [x for x in self._leads if x["url"] not in gone]
        save_leads(self._leads)
        self._leads_refresh()
        self._leads_say(f"Удалено: {len(items)} · Ctrl+Z — вернуть")

    def _leads_undo(self):
        if not self._leads_trash:
            return
        have = {x["url"] for x in self._leads}
        back = [x for x in self._leads_trash if x["url"] not in have]
        self._leads.extend(back)
        self._leads_trash = []
        save_leads(self._leads)
        self._leads_refresh(select=back[0]["url"] if back else None)
        self._leads_say(f"✓ Возвращено: {len(back)}")

    def _leads_export(self):
        import csv
        items = sorted(self._leads_filtered(self._leads), key=lambda x: x["ts"])
        if not items:
            self._leads_say("За этот период и проект записей нет.")
            return
        path = os.path.join(BASE, "zapisi_kandidatov.csv")
        try:
            with open(path, "w", encoding="utf-8-sig", newline="") as f:
                wr = csv.writer(f, delimiter=";")
                wr.writerow(["Дата", "Время", "Проект", "Лид", "Заметка", "Ссылка"])
                for x in items:
                    dt = datetime.datetime.fromtimestamp(x["ts"])
                    wr.writerow([f"{dt:%d.%m.%Y}", f"{dt:%H:%M}", x.get("project", ""), x.get("id", ""),
                                 x.get("note", ""), x["url"]])
            self._leads_say(f"✓ Выгружено: {len(items)} · {path}")
            try:
                os.startfile(path)
            except Exception:
                pass
        except Exception:
            log("Не удалось выгрузить записи", exc=True)
            self._leads_say("⚠ Не удалось сохранить CSV (возможно, файл открыт в Excel).")

    def _vac_row_values(self, k):
        out = []
        for _c, _t, fld, *_r in self._vac_spec:
            if fld == "адрес":
                v = short_address(k.get("адрес", ""), k.get("город", ""))
            elif fld == "город":
                v = self._city_cell(k)
            elif fld == "возраст":
                v = (k.get(fld, "") or "").strip() or "—"
            else:
                v = k.get(fld, "")
            out.append(v)
        return tuple(out)

    def _layout_for_mode(self):
        # В режиме «Купер» результаты — это тарифы, поэтому список вакансий прячем,
        # а тарифам отдаём всё место.
        cooper = self._mode() == "Купер"
        has1 = str(self.pane1) in [str(x) for x in self.pw.panes()]
        try:
            if cooper and has1:
                self.pw.forget(self.pane1)
                self.bottom.rowconfigure(0, weight=7)
                self.bottom.rowconfigure(1, weight=5)
                self._rate_vsb.grid(row=0, column=1, sticky="ns")
                self.tree_rate.configure(displaycolumns=("sheet", "info"))
                self.lbl_rates_title.configure(text="Тарифы Купер — найдено по поиску")
            elif not cooper and not has1:
                self.pw.insert(0, self.pane1, weight=5)
                self.root.after(150, self._restore_sash)
                self.bottom.rowconfigure(0, weight=0)
                self.bottom.rowconfigure(1, weight=1)
                self._rate_vsb.grid_remove()
                self.tree_rate.configure(displaycolumns=("sheet", "svc", "info"))
                self._fit_rate_pane()
                self.lbl_rates_title.configure(text="Ставки по городу выбранной вакансии")
        except Exception:
            log("Не удалось перестроить окно под режим", exc=True)
        # районы относятся к городу текущего поиска — при смене вкладки начинаем заново
        try:
            self._dist_city = ""
            self.f_dist.set("")
            self._refresh_districts()
        except AttributeError:
            pass

    def _initial_geometry(self, w, h):
        """Сохранённые размер и положение окна; если они вне экрана — обычные."""
        g = self._win_geom or ""
        m = re.fullmatch(r"(\d+)x(\d+)([+-]-?\d+)([+-]-?\d+)", g)
        if m:
            try:
                gw, gh = int(m.group(1)), int(m.group(2))
                gx, gy = int(m.group(3).replace("+-", "-")), int(m.group(4).replace("+-", "-"))
                rx, ry = self.root.winfo_vrootx(), self.root.winfo_vrooty()
                rw = max(self.root.winfo_vrootwidth(), self.root.winfo_screenwidth())
                rh = max(self.root.winfo_vrootheight(), self.root.winfo_screenheight())
                if (400 <= gw <= rw + 40 and 300 <= gh <= rh + 40
                        and rx - gw + 120 <= gx <= rx + rw - 120 and ry <= gy <= ry + rh - 80):
                    return g
            except (ValueError, tk.TclError):
                pass
        return f"{w}x{h}+20+20"

    def _capture_window(self):
        # запоминаем текущий размер/положение окна и положение разделителя списков
        try:
            st = self.root.state()
            if st == "iconic":
                return
            if st == "zoomed":
                self._win_state = "zoomed"
            else:
                self._win_state = "normal"
                self._win_geom = self.root.geometry()
            h = self.pw.winfo_height()
            if h > 150 and len(self.pw.panes()) == 2:
                self._sash_ratio = round(self.pw.sashpos(0) / h, 4)
        except (tk.TclError, AttributeError):
            pass

    def _restore_sash(self):
        try:
            h = self.pw.winfo_height()
            if self._sash_ratio and h > 150 and len(self.pw.panes()) == 2:
                self.pw.sashpos(0, int(h * self._sash_ratio))
        except (tk.TclError, AttributeError):
            pass

    def _save_window_state(self):
        self._geo_save_id = None
        self._save_config()

    def _on_close(self):
        try:
            self._save_config()
            save_districts()
        except Exception:
            pass
        self.root.destroy()

    def _on_root_configure(self, e):
        if e.widget is not self.root:
            return
        if self._geo_save_id:
            try:
                self.root.after_cancel(self._geo_save_id)
            except Exception:
                pass
        self._geo_save_id = self.root.after(1500, self._save_window_state)
        if self._rescale_id:
            self.root.after_cancel(self._rescale_id)
        self._rescale_id = self.root.after(120, self._apply_scale)

    def _rewrap_keys(self, width=None):
        """Ширина переноса текста: левая и правая колонки — по половине окна, длинные поля — на всю."""
        try:
            w = width or self.key_scroll.canvas.winfo_width()
            if w < 50:
                return
            half = max(150, (w - 20) // 2)
            for key, lbl in self.key_labels.items():
                tw = self.key_titles[key].winfo_reqwidth()
                if self._key_side.get(key) == "wide":
                    wl = max(160, w - tw - 24)
                else:
                    wl = max(70, half - tw - 12)
                lbl.configure(wraplength=wl)
        except (tk.TclError, AttributeError):
            pass

    def _apply_key_spacing(self, sc):
        """Расстояние между строками ключевых полей: от настройки «Вид» (компактные/обычные/
        крупные) и масштаба шрифта — при компактном виде в блок влезает больше строк."""
        base = KEYGAP_CHOICES.get(self.key_gap_name.get(), 0)
        gap = max(0, round(base * sc))
        self._key_gap = gap
        try:
            for key, lbl in self.key_labels.items():
                if lbl.winfo_manager() != "grid":      # скрытую строку не возвращаем
                    continue
                lbl.grid_configure(pady=gap)
                self.key_titles[key].grid_configure(pady=gap)
        except (tk.TclError, AttributeError):
            pass

    def _apply_scale(self):
        # шрифт и высота строк растут/уменьшаются вместе с окном
        self._rescale_id = None
        w, h = self.root.winfo_width(), self.root.winfo_height()
        if w < 50 or h < 50:
            return
        sc = max(0.7, min(1.7, min(w / BASE_W, h / BASE_H))) * UI["font"]
        if abs(sc - self._scale) < 0.02:
            return
        self._scale = sc
        scale_fonts(sc)
        ttk.Style(self.root).configure("Treeview", rowheight=max(18, round(TREE_ROW * sc)))
        self._apply_key_spacing(sc)
        self.root.after_idle(self._rewrap_keys)

    def open_settings(self):
        w = getattr(self, "_set_win", None)
        try:
            if w is not None and w.winfo_exists():
                w.deiconify()
                w.lift()
                return
        except Exception:
            pass
        t = self.t
        w = self._set_win = tk.Toplevel(self.root)
        w.title("Настройки — " + APP_NAME)
        w.geometry("820x560+120+80")
        w.configure(bg=t["bg"])
        body = ttk.Frame(w, padding=16)
        body.pack(fill="both", expand=True)
        # настройки разложены по вкладкам: что где лежит — видно сразу
        nb = ttk.Notebook(body)
        nb.pack(side="top", fill="both", expand=True)

        def _tab(title):
            f_ = ttk.Frame(nb, padding=16)
            nb.add(f_, text=f"  {title}  ")
            return f_
        tab_look, tab_list, tab_data = _tab("Внешний вид"), _tab("Список вакансий"), _tab("Данные")
        tab_proj = _tab("Проекты (Оффлайн)")
        tab_inc, tab_pay, tab_upd = _tab("Доход"), _tab("Выплаты"), _tab("Обновление программы")

        # --- Внешний вид ---
        look = ttk.LabelFrame(tab_look, text=" Оформление ", padding=12)
        look.grid(row=0, column=0, sticky="ew")
        vrow = ttk.Frame(look)
        vrow.grid(row=0, column=0, sticky="w")
        ttk.Label(vrow, text="Тема:").grid(row=0, column=0, sticky="w", pady=3)
        cb = ttk.Combobox(vrow, textvariable=self.theme_var, values=list(THEMES), state="readonly", width=10)
        cb.grid(row=0, column=1, sticky="w", padx=(8, 0))
        cb.bind("<<ComboboxSelected>>", self.on_theme_change)
        ttk.Label(vrow, text="Шрифт, %:").grid(row=1, column=0, sticky="w", pady=3)
        cbf = ttk.Combobox(vrow, textvariable=self.ui_font, values=FONT_CHOICES, state="readonly", width=8)
        cbf.grid(row=1, column=1, sticky="w", padx=(8, 0))
        ttk.Label(vrow, text="Кнопки:").grid(row=2, column=0, sticky="w", pady=3)
        cbp = ttk.Combobox(vrow, textvariable=self.ui_pad, values=list(PAD_CHOICES), state="readonly", width=14)
        cbp.grid(row=2, column=1, sticky="w", padx=(8, 0))
        ttk.Label(vrow, text="Размер окна:").grid(row=3, column=0, sticky="w", pady=3)
        cbw = ttk.Combobox(vrow, textvariable=self.win_preset, values=list(WIN_PRESETS), state="readonly", width=18)
        cbw.grid(row=3, column=1, sticky="w", padx=(8, 0))
        ttk.Label(vrow, text="Строки полей:").grid(row=4, column=0, sticky="w", pady=3)
        cbg = ttk.Combobox(vrow, textvariable=self.key_gap_name, values=list(KEYGAP_CHOICES), state="readonly", width=14)
        cbg.grid(row=4, column=1, sticky="w", padx=(8, 0))
        for c_ in (cbf, cbp, cbg):
            c_.bind("<<ComboboxSelected>>", lambda _e: self.on_ui_change())
        cbw.bind("<<ComboboxSelected>>", lambda _e: self.on_window_preset())
        ttk.Checkbutton(look, text="Поверх всех окон", variable=self.topmost,
                        command=self.toggle_top).grid(row=1, column=0, sticky="w", pady=(8, 0))

        colf = ttk.LabelFrame(tab_look, text=" Цвета ", padding=12)
        colf.grid(row=1, column=0, sticky="ew", pady=(14, 0))
        ttk.Label(colf, text="Неактуальные вакансии (закрытые, с пустой актуальностью):").grid(
            row=0, column=0, columnspan=3, sticky="w")
        swatch = tk.Label(colf, text="  Пример: неактуальная вакансия  ", bg=t["field"],
                          fg=self._inactive_base() or dim_color(t["muted"], t["field"]), padx=6, pady=4)
        swatch.grid(row=1, column=0, sticky="w", pady=(8, 0))
        ttk.Button(colf, text="Выбрать цвет…",
                   command=lambda: self.pick_inactive_color(swatch)).grid(row=1, column=1, padx=(10, 0), pady=(8, 0))
        ttk.Button(colf, text="По умолчанию",
                   command=lambda: self.reset_inactive_color(swatch)).grid(row=1, column=2, padx=(6, 0), pady=(8, 0))
        ttk.Label(colf, text="Этим цветом строка выделяется и когда вы её выбираете.",
                  style="Muted.TLabel").grid(row=2, column=0, columnspan=3, sticky="w", pady=(6, 0))

        # --- Список вакансий ---
        showf = ttk.LabelFrame(tab_list, text=" Что показывать в списке ", padding=12)
        showf.grid(row=0, column=0, sticky="ew")
        ttk.Checkbutton(showf, text="Только актуальные вакансии", variable=self.only_active,
                        command=self.on_filter_change).grid(row=0, column=0, sticky="w", pady=3)
        ttk.Checkbutton(showf, text="Показывать неактуальные серым (внизу списка)",
                        variable=self.show_inactive, command=self.on_filter_change).grid(
            row=1, column=0, sticky="w", pady=3)
        ttk.Label(showf, text="Работает вместе с «Только актуальные». Цвет настраивается во вкладке «Внешний вид».",
                  style="Muted.TLabel", wraplength=640).grid(row=2, column=0, sticky="w", padx=(24, 0))
        ttk.Checkbutton(showf, text="Метка «новое» на вакансиях (сутки)", variable=self.new_marks,
                        command=self.on_new_marks_toggle).grid(row=3, column=0, sticky="w", pady=(8, 3))
        ttk.Checkbutton(showf, text="Показывать фильтр «Услуга» в поиске", variable=self.svc_filter_on,
                        command=self.on_svc_filter_toggle).grid(row=4, column=0, sticky="w", pady=3)
        tarf = ttk.LabelFrame(tab_list, text=" Ставка ", padding=12)
        tarf.grid(row=1, column=0, sticky="ew", pady=(14, 0))
        ttk.Checkbutton(tarf, text="Спец. тариф (ставка от администратора)", variable=self.use_special,
                        command=self.on_special_change).grid(row=0, column=0, sticky="w", pady=3)

        # --- Данные ---
        updf = ttk.LabelFrame(tab_data, text=" Обновление базы ", padding=12)
        updf.grid(row=0, column=0, sticky="ew")
        ttk.Label(updf, text="Автообновление базы:").grid(row=0, column=0, sticky="w", pady=3)
        ref_labels = {"каждые 5 минут": 5, "каждые 15 минут": 15,
                      "каждые 30 минут": 30, "только вручную": 0}
        cur = next((k for k, v in ref_labels.items() if v == self.refresh_min.get()),
                   "каждые 5 минут")
        rv = tk.StringVar(value=cur)
        cbr = ttk.Combobox(updf, textvariable=rv, values=list(ref_labels), state="readonly", width=18)
        cbr.grid(row=0, column=1, sticky="w", padx=(8, 0))

        def on_ref(_e=None):
            self.refresh_min.set(ref_labels[rv.get()])
            self._save_config()
            if not self._loading:
                self._next_refresh = time.monotonic() + self._interval()
            self._render_banner()
        cbr.bind("<<ComboboxSelected>>", on_ref)
        ttk.Checkbutton(updf, text="Автопроверка ставок после обновления", variable=self.auto_audit,
                        command=self.on_auto_audit_toggle).grid(row=1, column=0, columnspan=2, sticky="w", pady=(8, 3))
        data_fr = ttk.LabelFrame(tab_data, text=" Состояние данных ", padding=12)
        data_fr.grid(row=1, column=0, sticky="ew", pady=(14, 0))
        ttk.Label(data_fr, text="Какие листы загрузились, а какие нет, и когда обновлялась база.",
                  style="Muted.TLabel").pack(side="left")
        ttk.Button(data_fr, text="Состояние данных…", command=self.open_data_state).pack(side="right", padx=(12, 0))
        for f_ in (tab_look, tab_list, tab_data):
            f_.columnconfigure(0, weight=1)

        right = ttk.LabelFrame(tab_proj, text=" Какие услуги учитывать и по какой таблице считать ставку ", padding=12)
        right.grid(row=0, column=0, sticky="nw")
        self.svc_checks = []
        for i, name in enumerate(OFFLINE_SERVICES):
            chk = ttk.Checkbutton(right, text=name, variable=self.svc_vars[name],
                                  command=self.on_service_change)
            chk.grid(row=i, column=0, sticky="w", padx=(0, 12), pady=3)
            self.svc_checks.append(chk)
            cbt = ttk.Combobox(right, textvariable=self.svc_tables[name],
                               values=TABLE_CHOICES, state="readonly", width=24)
            cbt.grid(row=i, column=1, sticky="w", pady=3)
            cbt.bind("<<ComboboxSelected>>", lambda _e: self.on_service_change())
        ttk.Label(right, text=OTHER_SVC).grid(
            row=len(OFFLINE_SERVICES), column=0, sticky="w", padx=(22, 12), pady=3)
        cbo = ttk.Combobox(right, textvariable=self.svc_tables[OTHER_SVC],
                           values=TABLE_CHOICES, state="readonly", width=24)
        cbo.grid(row=len(OFFLINE_SERVICES), column=1, sticky="w", pady=3)
        cbo.bind("<<ComboboxSelected>>", lambda _e: self.on_service_change())

        inc_fr = ttk.LabelFrame(tab_inc, text=" Примерный доход за месяц (допущения) ", padding=12)
        inc_fr.grid(row=0, column=0, sticky="nw")
        ttk.Checkbutton(inc_fr, text="Показывать в карточке вакансии", variable=self.income_on,
                        command=self.on_income_change).grid(row=0, column=0, columnspan=6, sticky="w")
        for i_, (lbl_, var_) in enumerate((
                ("Смен в месяц, если график не указан", self.inc_shifts),
                ("Часов в смене, если не указано", self.inc_hours),
                ("Пикер: пиков в час", self.inc_picks),
                ("Универсал: РТЗ-единиц в час", self.inc_units),
                ("Курьер: заказов в час", self.inc_orders),
                ("Авто-курьер: км на заказ", self.inc_km))):
            r_, c_ = 1 + i_ // 3, (i_ % 3) * 2
            ttk.Label(inc_fr, text=lbl_ + ":").grid(row=r_, column=c_, sticky="w", padx=(0, 6), pady=3)
            ttk.Entry(inc_fr, textvariable=var_, width=6).grid(row=r_, column=c_ + 1, sticky="w", padx=(0, 18))
        tab_pay.columnconfigure(0, weight=1)
        pay_fr = ttk.LabelFrame(tab_pay, text=" Строка «Выплаты» в карточке и в копировании (Оффлайн, Онлайн, Купер) ", padding=12)
        pay_fr.grid(row=0, column=0, sticky="ew")
        pay_fr.columnconfigure(1, weight=1)
        ttk.Checkbutton(pay_fr, text="Показывать «Выплаты» в карточке и в копировании", variable=self.payout_on,
                        command=self.on_payout_change).grid(row=0, column=0, columnspan=2, sticky="w")
        for i_, (lbl_, var_) in enumerate((
                ("Квалифицированные, неквалифицированные услуги и продавец за прилавок:", self.payout_fast),
                ("Остальные услуги:", self.payout_slow),
                ("Если услуга не указана:", self.payout_any),
                ("Онлайн (все вакансии):", self.payout_online),
                ("Купер:", self.payout_cooper),
                ("Добавлять после этого (раз в неделю, 3-е лицо):", self.payout_tail))):
            ttk.Label(pay_fr, text=lbl_).grid(row=1 + i_, column=0, sticky="w", padx=(0, 8), pady=3)
            ttk.Entry(pay_fr, textvariable=var_, width=50).grid(row=1 + i_, column=1, sticky="ew", pady=3)
        tab_upd.columnconfigure(0, weight=1)
        upd_fr = ttk.LabelFrame(tab_upd, text=" Обновления программы ", padding=12)
        upd_fr.grid(row=0, column=0, sticky="ew")
        upd_fr.columnconfigure(1, weight=1)
        ttk.Label(upd_fr, text=f"Версия: {APP_VERSION}" + (
            "" if os.environ.get("TVS_LAUNCHER") else "   (запущено не через лаунчер — только уведомления)")
                  ).grid(row=0, column=0, columnspan=3, sticky="w")
        ttk.Label(upd_fr, text="Папка, ссылка или gsheet:ID (пусто — найти TVS_updates сама):").grid(row=1, column=0, sticky="w", pady=4)
        ent_ = ttk.Entry(upd_fr, textvariable=self.update_source, width=50)
        ent_.grid(row=1, column=1, sticky="ew", padx=8)
        ent_.bind("<FocusOut>", lambda e: self._save_config())
        btns_ = ttk.Frame(upd_fr)
        btns_.grid(row=1, column=2)
        ttk.Button(btns_, text="Проверить сейчас",
                   command=lambda: self.check_update(manual=True)).pack(side="left")
        ttk.Button(btns_, text="Выбрать файл…", command=self.pick_update_file).pack(side="left", padx=(6, 0))
        ttk.Label(upd_fr, text=f"Без папок и сети: положите присланный файл TVS_update.zip в папку программы — "
                               f"{APP_DIR}", style="Muted.TLabel", wraplength=700).grid(
            row=4, column=0, columnspan=3, sticky="w", pady=(6, 0))
        ttk.Checkbutton(upd_fr, text="Проверять автоматически (при запуске и раз в 30 минут)",
                        variable=self.update_auto, command=self._save_config).grid(
            row=2, column=0, columnspan=3, sticky="w")
        ttk.Label(upd_fr, textvariable=self.upd_status, style="Muted.TLabel", wraplength=700).grid(
            row=3, column=0, columnspan=3, sticky="w", pady=(4, 0))
        ttk.Button(body, text="Закрыть", style="Accent.TButton",
                   command=w.destroy).pack(side="top", anchor="e", pady=(12, 0))
        # размер — по содержимому (раньше был жёсткий 820×560 и правая часть обрезалась)
        try:
            w.update_idletasks()
            sw_, sh_ = w.winfo_screenwidth(), w.winfo_screenheight()
            ww_ = min(max(w.winfo_reqwidth() + 20, 820), sw_ - 40)
            wh_ = min(max(w.winfo_reqheight() + 20, 400), sh_ - 100)
            w.geometry(f"{ww_}x{wh_}+100+40")
            w.minsize(min(ww_, 700), min(wh_, 480))
        except tk.TclError:
            pass

    def on_filter_change(self):
        self._save_config()
        self._update_filter_values()
        self.search_vacancies()

    def on_ui_change(self):
        # шрифт / размер кнопок: пересобираем стили и масштаб
        UI["font"] = max(0.5, min(1.5, int(self.ui_font.get()) / 100))
        UI["pad"] = PAD_CHOICES.get(self.ui_pad.get(), 0.55)
        self.on_theme_change()

    def on_window_preset(self):
        w_, h_ = WIN_PRESETS.get(self.win_preset.get(), (640, 860))
        try:
            self.root.state("normal")
        except Exception:
            pass
        self.root.geometry(f"{w_}x{h_}")
        self.root.update_idletasks()
        self._save_config()

    def on_theme_change(self, _event=None):
        self.theme_name = self.theme_var.get()
        self.t = apply_theme(self.root, self.theme_name)
        self._save_config()
        try:
            self.tree_vac.tag_configure("okey", foreground=self.t["okey"])
            self._apply_inactive_style()
            self.key_scroll.canvas.configure(bg=self.t["bg"])
            if getattr(self, "_set_win", None) is not None and self._set_win.winfo_exists():
                self._set_win.configure(bg=self.t["bg"])
        except Exception:
            pass
        self._scale = 0.0
        self._apply_scale()
        self._render_banner()

    def on_special_change(self):
        # Спец.фильтр включили/выключили — пересчитать ставки.
        self._save_config()
        self.on_vac_select()
        self.root.after(1500, lambda: self._auto_audit_start(force=True))

    def on_service_change(self):
        # Включили/выключили услуги проектов — пересчитать ставки.
        self._save_config()
        self.on_vac_select()
        self.root.after(1500, lambda: self._auto_audit_start(force=True))

    def _on_service_soon(self, *_):
        if getattr(self, "_after_svc", None):
            self.root.after_cancel(self._after_svc)
        self._after_svc = self.root.after(250, self.on_vac_select)

    # ---------- загрузка ----------
    def set_status(self, text):
        self.root.after(0, lambda: self.status.config(text=text))

    # ---------- карта Купер ----------
    def _update_map_button(self):
        if self._mode() == "Купер":
            if not self.btn_map.winfo_ismapped():
                self.btn_map.pack(side="right", padx=(0, 8))
        else:
            self.btn_map.pack_forget()

    def open_map(self):
        try:
            import kuper_map
        except Exception as e:
            log(f"Карта: не загрузился kuper_map.py: {e}", exc=True)
            messagebox.showerror(
                "Карта Купер",
                f"Не удалось загрузить модуль карты:\n{type(e).__name__}: {e}\n\n"
                "Запуск из exe: запустите build_launcher.bat (он встроит карту в программу и соберёт "
                "новый exe), затем замените exe.\n"
                "Запуск из PyCharm: kuper_map.py должен лежать рядом с sheets_search.py.")
            return
        w = getattr(self, "_map_win", None)
        try:
            if w is not None and w.win.winfo_exists():
                w.win.deiconify()
                w.win.lift()
                return
        except Exception:
            pass
        try:
            self._map_win = kuper_map.open_map_window(self.root, self.t, BASE, log)
        except Exception as e:
            log(f"Карта: ошибка открытия окна: {e}", exc=True)
            messagebox.showerror("Карта Купер", f"Не удалось открыть карту:\n{e}")

    # ---------- сеть / прокси ----------
    def open_network(self):
        w = getattr(self, "_net_win", None)
        try:
            if w is not None and w.winfo_exists():
                w.deiconify()
                w.lift()
                return
        except Exception:
            pass
        t = self.t
        w = self._net_win = tk.Toplevel(self.root)
        w.title("Сеть — подключение к Google")
        w.geometry("660x720+90+30")
        w.configure(bg=t["bg"])
        # панель кнопок закрепляем внизу окна ПЕРВОЙ — тогда она не обрезается при любом
        # масштабе экрана и размере шрифта
        bar = ttk.Frame(w, padding=(16, 8))
        bar.pack(side="bottom", fill="x")
        body = ttk.Frame(w, padding=16)
        body.pack(side="top", fill="both", expand=True)
        ttk.Label(body, text="Подключение к Google Таблицам",
                  style="Section.TLabel").pack(anchor="w")
        ttk.Label(body, wraplength=590, justify="left", style="Muted.TLabel",
                  text="Если база грузится очень долго или не грузится — пустите программу "
                       "через прокси (например, Clash Verge — он должен быть запущен).").pack(
            anchor="w", pady=(4, 12))
        mode = tk.StringVar(value=self.net_mode.get())
        url = tk.StringVar(value=self.net_url.get())
        ttk.Radiobutton(body, text="Автоматически (системный прокси Windows, если он включён)",
                        value="auto", variable=mode).pack(anchor="w", pady=2)
        row = ttk.Frame(body)
        row.pack(fill="x", pady=2)
        ttk.Radiobutton(row, text="Свой прокси:", value="manual", variable=mode).pack(side="left")
        ttk.Entry(row, textvariable=url, width=32).pack(side="left", padx=8)
        ttk.Radiobutton(body, text="Без прокси (напрямую)", value="off",
                        variable=mode).pack(anchor="w", pady=2)
        ttk.Label(body, wraplength=590, justify="left", style="Muted.TLabel",
                  text="Для Clash Verge адрес такой: http://127.0.0.1:ПОРТ. Порт смотрите в "
                       "Clash Verge → Настройки → «Настройка порта» (у вас 12334). "
                       "Или нажмите «Найти прокси» — программа найдёт его сама.").pack(
            anchor="w", pady=(8, 4))
        ttk.Label(body, wraplength=590, justify="left", style="Muted.TLabel",
                  text="Чтобы в туннель (Clash Verge / КИБЕРПОРТАЛ) шла только эта программа, а "
                       "браузер и CRM — напрямую: в клиенте добавьте TochnoVSrok.exe в белый "
                       "список приложений (или правило PROCESS-NAME). Тогда здесь выберите "
                       "«Без прокси (напрямую)».").pack(anchor="w", pady=(0, 10))

        ip_var = tk.StringVar(value=self.net_ip.get())
        ttk.Label(body, text="Свой IP-адрес для sheets.googleapis.com (вместо файла hosts):",
                  style="Section.TLabel").pack(anchor="w", pady=(4, 2))
        ip_row = ttk.Frame(body)
        ip_row.pack(fill="x")
        ttk.Entry(ip_row, textvariable=ip_var, width=26).pack(side="left")
        ttk.Label(ip_row, style="Muted.TLabel", wraplength=380, justify="left",
                  text="  например 142.250.74.10 или 1.2.3.4:443. Пусто — обычный DNS."
                  ).pack(side="left")
        ttk.Label(body, wraplength=590, justify="left", style="Muted.TLabel",
                  text="Программа сама подключится к этому адресу, а имя сайта для проверки "
                       "сертификата останется настоящим. Работает, если по адресу отвечает "
                       "именно Google (его IP) или ваш сервер с настоящим сертификатом Google "
                       "(например, прозрачный TCP-проброс). Обычный прокси с другим сертификатом "
                       "не подойдёт.").pack(anchor="w", pady=(2, 0))

        px_var = tk.StringVar(value=self.avito_px.get())
        ttk.Label(body, text="Прокси для Авито (через пробел, по очереди при блокировке):",
                  style="Section.TLabel").pack(anchor="w", pady=(10, 2))
        ttk.Entry(body, textvariable=px_var).pack(fill="x")
        ttk.Label(body, wraplength=590, justify="left", style="Muted.TLabel",
                  text="Формат: http://логин:пароль@ip:порт или ip:порт. Используются только для "
                       "чтения ссылок Авито, и только если напрямую Авито не отдал страницу. "
                       "Нужны ваши собственные рабочие HTTP-прокси.").pack(anchor="w", pady=(2, 0))

        result = ttk.Label(body, text="", wraplength=590, justify="left", padding=10,
                           style="BannerMuted.TLabel")
        result.pack(fill="x", pady=(10, 0))

        def show(text, ok=None):
            try:
                if w.winfo_exists():
                    result.configure(text=text, style="BannerMuted.TLabel" if ok is None else
                                     ("BannerOk.TLabel" if ok else "BannerErr.TLabel"))
            except Exception:
                pass

        def post(fn):
            try:
                w.after(0, fn)
            except Exception:
                pass

        def check_ip():
            try:
                return parse_override(ip_var.get()), True
            except ValueError as e:
                show(f"✗ Свой IP: {e}", False)
                return None, False

        def do_test():
            ov, good = check_ip()
            if not good:
                return
            proxy = effective_proxy(mode.get(), url.get())
            show("Проверяю соединение…" + (f" (через {proxy})" if proxy else " (напрямую)"))

            def work():
                saved_ov = dict(HOST_OVERRIDES)
                HOST_OVERRIDES.clear()
                if ov:
                    HOST_OVERRIDES[OVERRIDE_HOSTS[0]] = ov
                try:
                    ok, dt, msg = test_connection(proxy, 12)
                finally:
                    HOST_OVERRIDES.clear()
                    HOST_OVERRIDES.update(saved_ov)
                how = (f"через {proxy}" if proxy else "напрямую") + (
                    f", IP {ov[0]}:{ov[1]}" if ov and not proxy else "")
                if ok:
                    post(lambda: show(f"✓ Работает ({how}): {msg}, {dt:.1f} с", True))
                else:
                    post(lambda: show(f"✗ Не работает ({how}): {msg}", False))
            threading.Thread(target=work, daemon=True).start()

        def do_compare():
            proxy = effective_proxy(mode.get(), url.get()) or effective_proxy("manual", url.get())
            show("Замеряю: напрямую и через прокси…")

            def work():
                d = test_connection("", 12)
                lines = [f"Напрямую: {'работает' if d[0] else 'НЕ работает'}, {d[1]:.1f} с"
                         + ("" if d[0] else f" ({d[2][:70]})")]
                if proxy:
                    pr = test_connection(proxy, 12)
                    lines.append(f"Через {proxy}: {'работает' if pr[0] else 'НЕ работает'}, "
                                 f"{pr[1]:.1f} с" + ("" if pr[0] else f" ({pr[2][:70]})"))
                post(lambda: show("\n".join(lines)))
            threading.Thread(target=work, daemon=True).start()

        def do_find():
            show("Ищу прокси на этом компьютере…")

            def work():
                found = detect_local_proxy()

                def apply():
                    if found:
                        mode.set("manual")
                        url.set(found)
                        show(f"✓ Найден рабочий прокси: {found}\nНажмите «Сохранить и обновить».", True)
                    else:
                        show("✗ Рабочий прокси не найден. Проверьте, что Clash Verge запущен "
                             "и в нём выбран узел/режим, через который открывается Google.", False)
                post(apply)
            threading.Thread(target=work, daemon=True).start()

        def do_save():
            ov, good = check_ip()
            if not good:
                return
            self.net_mode.set(mode.get())
            self.net_url.set(url.get().strip())
            self.net_ip.set(f"{ov[0]}:{ov[1]}" if ov and ov[1] != 443 else (ov[0] if ov else ""))
            self.avito_px.set(px_var.get().strip())
            AVITO_PROXIES[:] = parse_proxy_list(self.avito_px.get())
            _AVITO_GOOD["proxy"] = None
            self._apply_host_override()
            self._save_config()
            apply_network_settings(self.net_mode.get(), self.net_url.get())
            _GOOD_IPS.clear()
            w.destroy()
            self.reload(auto=False)

        ttk.Button(bar, text="Найти прокси", command=do_find).pack(side="left")
        ttk.Button(bar, text="Проверить", command=do_test).pack(side="left", padx=8)
        ttk.Button(bar, text="Замер", command=do_compare).pack(side="left")
        ttk.Button(bar, text="Сохранить и обновить", style="Accent.TButton",
                   command=do_save).pack(side="right")

        # высота окна — по содержимому (но не выше экрана), чтобы ничего не обрезалось
        try:
            w.update_idletasks()
            h = min(max(w.winfo_reqheight(), 520), w.winfo_screenheight() - 110)
            w.geometry(f"{max(w.winfo_reqwidth(), 660)}x{h}+90+30")
            w.minsize(560, 460)
        except tk.TclError:
            pass

    # ---------- журнал ----------
    @staticmethod
    def _read_log_tail(max_bytes=150_000, max_lines=600):
        try:
            with open(LOG_FILE, "rb") as f:
                f.seek(0, os.SEEK_END)
                size = f.tell()
                f.seek(max(0, size - max_bytes))
                data = f.read()
            lines = data.decode("utf-8", errors="replace").splitlines()
            if size > max_bytes and lines:
                lines = lines[1:]
            return "\n".join(lines[-max_lines:])
        except FileNotFoundError:
            return "(журнал пока пуст)"
        except Exception as e:
            return f"(не удалось прочитать журнал: {e})"

    def _inactive_base(self):
        c = (self.inactive_color.get() or "").strip()
        return c if re.match(r"^#[0-9a-fA-F]{6}$", c) else ""

    def _apply_inactive_style(self):
        """Неактуальные вакансии: серый текст в списке. Цвет — свой (Настройки → Внешний вид) или серый по теме."""
        base = self._inactive_base()
        fg = base or dim_color(self.t["muted"], self.t["field"])
        try:
            self.tree_vac.tag_configure("inactive", foreground=fg)
        except Exception:
            pass
        self._vac_sel_style()

    def _vac_sel_style(self):
        """Выбранная неактуальная строка заливается серым, а не синим, — сразу видно, что вакансия закрыта."""
        try:
            sel = self.tree_vac.selection()
            inactive = bool(sel) and "inactive" in self.tree_vac.item(sel[0], "tags")
            if inactive:
                bg = self._inactive_base() or self.t["muted"]
                r, g, b = (int(bg[i:i + 2], 16) for i in (1, 3, 5))
                fg = "#111111" if (0.299 * r + 0.587 * g + 0.114 * b) > 150 else "#ffffff"
            else:
                bg, fg = self.t["sel"], self.t["sel_fg"]
            ttk.Style(self.root).map("Vac.Treeview", background=[("selected", bg)], foreground=[("selected", fg)])
        except Exception:
            pass

    def pick_inactive_color(self, swatch=None):
        """Своё окно выбора цвета: палитра + ввод #rrggbb. Стандартное окно Windows в exe недоступно
        и могло открываться за окном настроек, когда включено «Поверх всех окон»."""
        try:
            parent = getattr(self, "_set_win", None) or self.root
            t = self.t
            cur = self._inactive_base() or t["muted"]
            dlg = tk.Toplevel(parent)
            dlg.title("Цвет неактуальных вакансий")
            dlg.configure(bg=t["bg"])
            dlg.transient(parent)
            dlg.resizable(False, False)
            try:
                dlg.attributes("-topmost", True)
            except Exception:
                pass
            try:
                dlg.geometry(f"+{parent.winfo_rootx() + 60}+{parent.winfo_rooty() + 80}")
            except Exception:
                pass
            body = ttk.Frame(dlg, padding=14)
            body.pack(fill="both", expand=True)
            var = tk.StringVar(value=cur)
            prev = tk.Label(body, text="  Пример: неактуальная вакансия  ", bg=t["field"], fg=cur, padx=8, pady=8)
            prev.grid(row=0, column=0, columnspan=8, sticky="ew", pady=(0, 10))
            err = ttk.Label(body, text="", style="Muted.TLabel")

            def show(c):
                var.set(c)
                try:
                    prev.configure(fg=c)
                    err.configure(text="")
                except Exception:
                    pass
            palette = ["#4f5565", "#6b7280", "#8a91a4", "#9ca3af", "#b0b6c3", "#c9cdd6", "#7c6f64", "#8b7355",
                       "#a67c52", "#7a8b6f", "#6f8f8f", "#6f7fa0", "#8f7fa8", "#a67f8f", "#b05a5a", "#c08a3e"]
            for i, c in enumerate(palette):
                tk.Button(body, bg=c, activebackground=c, width=4, height=1, relief="flat", bd=0,
                          command=lambda c=c: show(c)).grid(row=1 + i // 8, column=i % 8, padx=2, pady=2)
            row = ttk.Frame(body)
            row.grid(row=3, column=0, columnspan=8, sticky="ew", pady=(10, 0))
            ttk.Label(row, text="Свой цвет (#rrggbb):").pack(side="left")
            ent = ttk.Entry(row, textvariable=var, width=10)
            ent.pack(side="left", padx=(8, 0))
            err.grid(row=4, column=0, columnspan=8, sticky="w", pady=(4, 0))

            def apply_typed(_e=None):
                c = var.get().strip()
                c = c if c.startswith("#") else "#" + c
                if re.match(r"^#[0-9a-fA-F]{6}$", c):
                    show(c)
                    return c
                err.configure(text="Цвет вводится как #rrggbb, например #8a91a4")
                return None

            def ok():
                c = apply_typed()
                if c:
                    self.inactive_color.set(c)
                    self._after_inactive_color(swatch)
                    dlg.destroy()
            ent.bind("<Return>", lambda e: ok())
            btns = ttk.Frame(body)
            btns.grid(row=5, column=0, columnspan=8, sticky="e", pady=(12, 0))
            ttk.Button(btns, text="Отмена", command=dlg.destroy).pack(side="right")
            ttk.Button(btns, text="Готово", style="Accent.TButton", command=ok).pack(side="right", padx=(0, 8))
            dlg.bind("<Escape>", lambda e: dlg.destroy())
            ent.bind("<KeyRelease>", lambda e: apply_typed() if len(var.get().strip()) in (6, 7) else None)
            dlg.focus_force()
        except Exception:
            log("Не удалось открыть выбор цвета", exc=True)
            messagebox.showerror("Цвет", "Не удалось открыть выбор цвета, подробности в журнале.", parent=self.root)

    def reset_inactive_color(self, swatch=None):
        self.inactive_color.set("")
        self._after_inactive_color(swatch)

    def _after_inactive_color(self, swatch):
        self._apply_inactive_style()
        self._save_config()
        if swatch is not None:
            try:
                swatch.configure(fg=self._inactive_base() or dim_color(self.t["muted"], self.t["field"]))
            except Exception:
                pass

    def open_summary(self):
        w = getattr(self, "_sum_win", None)
        try:
            if w is not None and w.winfo_exists():
                w.deiconify()
                w.lift()
                return
        except Exception:
            pass
        t = self.t
        w = self._sum_win = tk.Toplevel(self.root)
        w.title("Сводка по базе — " + APP_NAME)
        w.geometry("820x600+110+80")
        w.configure(bg=t["bg"])
        bar = ttk.Frame(w, padding=(10, 10, 10, 6))
        bar.pack(fill="x")
        fr = ttk.Frame(w, padding=(10, 0, 10, 10))
        fr.pack(fill="both", expand=True)
        text = tk.Text(fr, wrap="word", relief="flat", bd=0, bg=t["field"], fg=t["fg"],
                       font=("Segoe UI", 10), padx=12, pady=10)
        sb = ttk.Scrollbar(fr, orient="vertical", command=text.yview)
        text.configure(yscrollcommand=sb.set, state="disabled")
        text.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")

        def fill():
            try:
                content = build_summary(self.records, getattr(self, "_last_diff", None), self._auto_audit)
            except Exception:
                log("Не удалось собрать сводку", exc=True)
                content = "Не удалось собрать сводку — подробности в журнале."
            text.configure(state="normal")
            text.delete("1.0", "end")
            text.insert("1.0", content)
            text.configure(state="disabled")

        def copy_all():
            w.clipboard_clear()
            w.clipboard_append(text.get("1.0", "end").strip())

        ttk.Button(bar, text="Обновить", style="Accent.TButton", command=fill).pack(side="left")
        ttk.Button(bar, text="Копировать", command=copy_all).pack(side="left", padx=8)
        ttk.Label(bar, text="по данным последней загрузки базы", style="Muted.TLabel").pack(side="left", padx=8)
        fill()

    def open_log(self):
        w = getattr(self, "_log_win", None)
        try:
            if w is not None and w.winfo_exists():
                w.deiconify()
                w.lift()
                return
        except Exception:
            pass
        t = self.t
        w = self._log_win = tk.Toplevel(self.root)
        w.title("Журнал работы — " + APP_NAME)
        w.geometry("940x580+80+60")
        w.configure(bg=t["bg"])
        bar = ttk.Frame(w, padding=(10, 10, 10, 6))
        bar.pack(fill="x")
        follow = tk.BooleanVar(value=True)

        def run_diag():
            log("Диагностика сети запущена вручную")
            threading.Thread(target=network_diagnostics, daemon=True).start()

        def copy_all():
            w.clipboard_clear()
            w.clipboard_append(text.get("1.0", "end"))

        def open_folder():
            try:
                os.startfile(BASE)
            except Exception:
                messagebox.showinfo("Журнал", f"Файл журнала: {LOG_FILE}", parent=w)

        ttk.Button(bar, text="Где нет ставки (по адресам)", style="Accent.TButton",
                   command=self.audit_rates).pack(side="left")
        ttk.Button(bar, text="Сводка по базе", command=self.open_summary).pack(side="left", padx=8)
        ttk.Button(bar, text="Диагностика сети", command=run_diag).pack(side="left")
        ttk.Button(bar, text="Копировать всё", command=copy_all).pack(side="left", padx=8)
        ttk.Button(bar, text="Открыть папку", command=open_folder).pack(side="left")
        ttk.Checkbutton(bar, text="Автопрокрутка", variable=follow).pack(side="left", padx=12)
        ttk.Label(bar, text="обновляется само", style="Muted.TLabel").pack(side="right")
        fr = ttk.Frame(w, padding=(10, 0, 10, 10))
        fr.pack(fill="both", expand=True)
        text = tk.Text(fr, wrap="none", relief="flat", bd=0, bg=t["field"], fg=t["fg"],
                       font=("Consolas", 9), padx=8, pady=6)
        sb = ttk.Scrollbar(fr, orient="vertical", command=text.yview)
        text.configure(yscrollcommand=sb.set, state="disabled")
        text.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        state = {"last": None}

        def refresh():
            try:
                if not w.winfo_exists():
                    return
                content = self._read_log_tail()
                if content != state["last"]:
                    state["last"] = content
                    pos = text.yview()[0]
                    text.configure(state="normal")
                    text.delete("1.0", "end")
                    text.insert("1.0", content)
                    text.configure(state="disabled")
                    if follow.get():
                        text.see("end")
                    else:
                        text.yview_moveto(pos)
                w.after(1500, refresh)
            except Exception:
                pass
        refresh()

    def reload(self, auto=False):
        # auto=True — фоновое автообновление (интерфейс не сбрасывается)
        if self._loading:
            return
        self._loading = True
        self._diag_started = False
        self._load_started = time.monotonic()
        self._progress_text = "подключение к Google…"
        self.btn_reload.state(["disabled"])
        if not auto:
            self.set_status("Загрузка...")
        self._render_banner()
        threading.Thread(target=self._load_thread, daemon=True).start()

    def _progress(self, text):
        self._progress_text = text
        self.root.after(0, self._render_banner)

    def _interval(self):
        m = self.refresh_min.get()
        return m * 60 if m > 0 else 10 ** 9

    def _refresh_network(self):
        # Если выбран локальный прокси (Clash), а он выключен — не мучаемся, идём напрямую.
        mode, url = self.net_mode.get(), self.net_url.get()
        eff = effective_proxy(mode, url)
        if eff and not _local_proxy_alive(eff):
            if NET.get("down") != eff:
                log(f"Прокси {eff} не отвечает (Clash выключен?) — работаю напрямую")
            NET["down"] = eff
            apply_network_settings("off", "")
        else:
            NET["down"] = ""
            apply_network_settings(mode, url)

    def _finish_load(self, error="", partial=False):
        self._loading = False
        self._last_duration = time.monotonic() - self._load_started
        self.btn_reload.state(["!disabled"])
        self._last_error = error
        self._partial = partial
        # при ошибке пробуем снова через минуту, иначе — по выбранному интервалу
        self._next_refresh = time.monotonic() + (60 if error else self._interval())
        self._render_banner()

    def _load_thread(self):
        log("Загрузка: старт")
        errors = []
        seen_new, fresh_n = None, 0
        try:
            self._refresh_network()
            if not NET["effective"] and not HOST_OVERRIDES and (not _GOOD_IPS
                                         or time.monotonic() - _LAST_PROBE > 900):
                self._progress("проверяю, какие адреса Google отвечают…")
                probe_google_ips()
            if self.service is None:
                t_auth = time.monotonic()
                self.service = get_service()
                log(f"Авторизация и создание клиента: {time.monotonic() - t_auth:.1f} с")
                socket.setdefaulttimeout(180)
                log("Google-сервис создан (авторизация ок)")
            old_records = list(self.records)
            records = load_all(self.service, self._progress, errors,
                               previous=old_records)
            diff = None
            if old_records and records:
                try:
                    self._progress("сравниваю с прошлой версией…")
                    diff = diff_records(old_records, records)
                    log_diff(diff)
                except Exception:
                    log("ОШИБКА сравнения баз", exc=True)
            if records:
                try:
                    seen_new, fresh_n = update_seen(records, self._seen)
                    if seen_new is not self._seen:
                        save_seen(seen_new)
                except Exception:
                    log("ОШИБКА меток «новое»", exc=True)
                    seen_new = None
            if not errors:
                save_cache(records)
        except Exception as e:
            log(f"ОШИБКА ЗАГРУЗКИ: {e}", exc=True)
            _GOOD_IPS.clear()          # в следующий раз проверим адреса заново
            msg = str(e)[:100]
            self.set_status("Ошибка: " + msg)
            self.root.after(0, lambda: self._finish_load(msg))
            return

        def done():
            err, partial = "", False
            try:
                if seen_new is not None:
                    self._seen, self._new_count = seen_new, fresh_n
                if errors:
                    names = ", ".join(errors[:3]) + ("…" if len(errors) > 3 else "")
                    if records and self.records:
                        err = "часть таблиц не обновилась, взяты прошлые данные: " + names
                        partial = True
                    else:
                        err = "не загрузились: " + names
                    log(f"Загрузка с ошибками: {errors}")
                if records:
                    self._apply_records(records)
                    self._change_text = diff_summary(diff) if diff is not None else ""
                    self._last_diff = diff
                    if errors:
                        self.set_status("Часть таблиц не обновилась — повторю через минуту")
                else:
                    err = err or "таблицы не загрузились"
            except Exception:
                log("ОШИБКА при заполнении интерфейса после загрузки", exc=True)
                err = "ошибка после загрузки — смотри sheets_search.log"
                self.set_status(err)
            self._finish_load(err, partial)
        self.root.after(0, done)

    def _apply_records(self, records):
        first = not self.records
        sig = hash(tuple((r["gid"], r["row"], r["text"]) for r in records))
        changed = sig != self._data_sig
        self._data_sig = sig
        self._last_ok = datetime.datetime.now()
        self._from_cache = False
        self._notice = ""
        prev = self.current_vac
        live_ids = {id(r) for r in records}
        for _k in [k for k in _EV_CACHE if k not in live_ids]:
            _EV_CACHE.pop(_k, None)
        self.records = records
        threading.Thread(target=prewarm_cache, args=(list(records),), daemon=True).start()
        if not getattr(self, "_geo_bulk_scheduled", False):
            self._geo_bulk_scheduled = True
            self.root.after(5000, self._geo_bulk_start)      # районы по всем адресам — в фоне
        log(f"Загрузка завершена: {len(records)} записей, изменения: {changed}")
        if first or changed:
            self.root.after(20000, self._auto_audit_start)

        if first:
            q = self.query.get()
            self.on_mode_change()
            if q.strip():
                self.query.set(q)
                self.search_vacancies()
            else:
                self.set_status(f"Загружено строк: {len(records)}")
            return
        if not changed:
            self.set_status(f"Данные без изменений · проверено в {self._last_ok:%H:%M:%S}")
            return

        # данные изменились: тихо перерисовываем, сохраняя запрос, фильтры и выбор
        self._update_filter_values()
        self.search_vacancies()
        had_query = bool(self.query.get().strip() or self.f_job.get().strip()
                         or self.f_city.get().strip())
        if prev is not None and had_query and self._mode() != "Купер":
            idx, moved = None, False
            for i, rec in enumerate(self.vacancies):
                if rec["gid"] == prev["gid"] and rec["text"] == prev["text"]:
                    idx = i
                    break
            if idx is None:
                for i, rec in enumerate(self.vacancies):
                    if rec["gid"] == prev["gid"] and rec["row"] == prev["row"]:
                        idx, moved = i, True
                        break
            if idx is not None:
                iid = str(idx)
                self.tree_vac.selection_set(iid)
                self.tree_vac.focus(iid)
                self.tree_vac.see(iid)
                self.on_vac_select()
                if moved:
                    self._notice = "⚠ выбранная вакансия изменилась в таблице"
            else:
                self._notice = "⚠ выбранная вакансия изменилась или пропала — проверь список"
        else:
            self.set_status(f"База обновлена · строк: {len(records)}")

    # ---------- плашка состояния / автообновление ----------
    @staticmethod
    def _mmss(sec):
        sec = max(0, int(sec))
        return f"{sec // 60}:{sec % 60:02d}"

    def _render_banner(self):
        try:                                   # значок ⚠ на кнопке «Данные», если есть проблемные листы
            bad = any(v.get("state") != "ok" for v in SHEET_STATUS.values())
            txt = "Настройки ⚠" if bad else "Настройки"
            if self.btn_settings.cget("text") != txt:
                self.btn_settings.config(text=txt)
        except (tk.TclError, AttributeError):
            pass
        if self._loading:
            sec = int(time.monotonic() - self._load_started)
            first = not self.records
            title = ("⟳  Собираю данные из Google Таблиц…" if first
                     else "⟳  Обновляю базу…")
            hint = f"{self._progress_text}  ·  {sec} с"
            if first:
                hint += "  ·  первая загрузка ~10 с"
            elif self._from_cache and self._cache_time:
                hint += f"  ·  пока показан кэш от {self._cache_time:%d.%m %H:%M}"
            self.banner_lbl.configure(text=title, style="BannerBusy.TLabel")
            self.banner_info.configure(text=hint)
            if not self._bar_on:
                self.banner_bar.grid()
                self.banner_bar.start(12)
                self._bar_on = True
            return
        if self._bar_on:
            self.banner_bar.stop()
            self.banner_bar.grid_remove()
            self._bar_on = False
        left = self._mmss(self._next_refresh - time.monotonic())
        if self._last_error:
            self.banner_lbl.configure(
                text="⚠  База обновлена частично" if getattr(self, "_partial", False)
                else "⚠  Не удалось обновить базу", style="BannerErr.TLabel")
            extra = (f"  ·  данные из кэша от {self._cache_time:%d.%m %H:%M}"
                     if self._from_cache and self._cache_time else "")
            hint = "" if NET.get("effective") else "  ·  можно подключить прокси: кнопка «Сеть»"
            if getattr(self, "_change_text", ""):
                hint = "  ·  " + self._change_text + hint
            hint += "  ·  клик — подробности"
            self.banner_info.configure(
                text=f"{self._last_error}{extra}{hint}  ·  повтор через {left}")
        elif self._last_ok:
            self.banner_lbl.configure(text="●  База актуальна", style="BannerOk.TLabel")
            parts = []
            if self._notice:
                parts.append(self._notice)
            dur = getattr(self, "_last_duration", None)
            if getattr(self, "_change_text", ""):
                parts.append("Изменения: " + self._change_text)
            if self._new_count and self.new_marks.get():
                parts.append(f"новых за сутки: {self._new_count}")
            aa = self._auto_audit
            if aa and self.auto_audit.get() and (aa["miss"] or aa["partial"]):
                s_ = f"⚠ без ставки: {aa['miss']}"
                if aa["partial"]:
                    s_ += f", неполных: {aa['partial']}"
                if aa["new"]:
                    s_ += f" (появилось новых: {aa['new']})"
                parts.append(s_ + " — клик")
            if self._update_ready:
                parts.append(f"⬆ версия {self._update_ready} установлена — клик, чтобы перезапустить")
            parts.append(f"обновлено в {self._last_ok:%H:%M:%S}"
                         + (f" (за {dur:.0f} с)" if dur else ""))
            parts.append(f"следующее через {left}" if self.refresh_min.get() > 0
                         else "автообновление выключено")
            self.banner_info.configure(text="  ·  ".join(parts))
        else:
            self.banner_lbl.configure(text="…", style="BannerMuted.TLabel")
            self.banner_info.configure(text="")

    def _tick(self):
        try:
            if (self._loading and not self._diag_started
                    and time.monotonic() - self._load_started > 25):
                self._diag_started = True
                log("Загрузка идёт дольше 25 с — запускаю диагностику сети")
                threading.Thread(target=network_diagnostics, daemon=True).start()
            if self.update_auto.get() and time.monotonic() >= self._upd_due:
                self._upd_due = time.monotonic() + 1800
                self.check_update()
            if time.monotonic() >= getattr(self, "_marks_due", 0):
                self._marks_due = time.monotonic() + 600
                self._refresh_new_marks()
            if not self._loading and time.monotonic() >= self._next_refresh:
                log("Автообновление таблиц")
                self.reload(auto=True)
            else:
                self._render_banner()
        except Exception:
            log("ОШИБКА в таймере автообновления", exc=True)
        finally:
            self.root.after(1000, self._tick)

    # ---------- режимы ----------
    def _mode(self):
        """Вкладка «Окей» работает на тех же листах и по тем же правилам, что «Оффлайн»;
        отличие одно — в ней только вакансии юр. лица О'КЕЙ (ставки берутся из таблицы ОКЕЙ)."""
        m = self.mode.get()
        return "Оффлайн" if m == "Окей" else m

    def _okey_tab(self):
        return self.mode.get() == "Окей"

    def on_mode_change(self):
        self._update_map_button()
        self._layout_for_mode()
        self._set_vac_columns(self._mode())
        # введённый адрес НЕ сбрасываем при смене режима — после переключения ищем по нему заново
        self.vacancies = []
        self.rates = []
        self.current_vac = None
        self.current_rate = None
        self._key = {}
        self.tree_vac.delete(*self.tree_vac.get_children())
        self.tree_rate.delete(*self.tree_rate.get_children())
        for lbl in self.key_labels.values():
            lbl.config(text="—")

        self.f_job.set("")
        self.f_city.set("")
        self._update_filter_values()

        self._reshow_key_rows()
        mode = self.mode.get()
        if mode == "Купер":
            self.show_all_rates_for_mode()
            self._cooper_card()
        elif mode == "Дом Лента":
            self.set_status("Режим: Дом Лента. Все вакансии — можно фильтровать")
        elif mode == "Окей":
            self.search_vacancies()      # вакансий мало — показываем все сразу
        elif self.query.get().strip():
            self.search_vacancies()
        else:
            self.set_status(f"Режим: {mode}. Введите улицу или город")

    def show_all_rates_for_mode(self):
        mode = self._mode()
        rate_sheets = set(MODES[mode]["rates"])
        job_f = norm(self.f_job.get()).strip()
        city_f = norm(self.f_city.get()).strip()
        words = self._query_words()
        self.rates = []
        for r in self._sheet_rows(rate_sheets):
            if (r["book"], r["gid"]) not in rate_sheets:
                continue
            city, role = r.get("coop_city"), r.get("coop_role")
            if city is not None or role is not None:
                # обычная строка тарифа: матчим фильтры строго по своим колонкам
                if job_f and (not role or job_f not in norm(role)):
                    continue
                if city_f and (not city or city_f not in norm(city)):
                    continue
                if words:
                    hay = norm(" ".join(x for x in (city, role, r.get("coop_type")) if x))
                    if not all(w in hay or w in r["search"] for w in words):
                        continue
            else:
                # заголовки/пояснения — пропускаем, если фильтры или поиск включены
                if job_f or city_f or words:
                    continue
            self.rates.append(r)
        self.tree_rate.delete(*self.tree_rate.get_children())
        for i, rec in enumerate(self.rates[:MAX_RESULTS]):
            self.tree_rate.insert("", "end", iid=str(i),
                                  values=("Купер", "", rec["text"][:140]))
        fparts = []
        if words:
            fparts.append("поиск")
        if job_f:
            fparts.append("должность")
        if city_f:
            fparts.append("город")
        ffilt = (" + фильтр: " + "+".join(fparts)) if fparts else ""
        self.set_status(f"Купер: {len(self.rates)} тарифов{ffilt}. Введите город или должность в поиск")

    # ---------- фильтры должность/город ----------
    # ---------- районы города ----------
    def _extra_city_variants(self, city, addr):
        """Для «города»-области: населённый пункт из адреса («г. Кингисепп») и из геокодера."""
        if not is_region_name(city):
            return [], ""
        out, shown = [], ""
        res = _DISTRICTS.get(_geo_key(city, norm(addr)))
        loc = (res.get("loc") or "").strip() if isinstance(res, dict) else ""
        ln = norm(loc)
        if ln and ln != city and not is_region_name(ln):
            out.append(ln)
            shown = loc
        for m in _LOC_TEXT_RX.finditer(addr or ""):
            cap = norm(m.group(1)).strip()
            for v in (cap, cap.split()[0] if cap else ""):
                if v and v not in out and not is_region_name(v):
                    out.append(v)
            shown = shown or m.group(1).strip().title()
        return out, shown

    def _geo_item(self, k):
        addr = (k.get("адрес") or "").strip()
        city = (k.get("город") or "").strip()
        if not addr or not city:
            return None
        return (_geo_key(norm(city), norm(addr)), addr, city)

    def _district_of(self, k):
        it = self._geo_item(k)
        return _DISTRICTS.get(it[0]) if it else None

    def _city_cell(self, k):
        city = (k.get("город") or "")[:20]
        short = district_short(self._district_of(k))
        return f"{city} · {short}" if short else city

    def _district_label(self, k):
        res = self._district_of(k)
        if res is not None:
            shown = district_display(res)
            if shown:
                return shown
            it = self._geo_item(k)
            if it and it[0].split("|", 1)[0] in cities_without_districts():
                return "в городе нет деления на районы"
            return "не определён"
        return "определяю…" if self._geo_busy else "—"

    def _geo_enqueue(self, items, front=False):
        """Добавляет адреса в очередь определения районов. front=True — вперёд очереди
        (город, который сейчас смотрит человек), остальное догружается в фоне."""
        with self._geo_lock:
            new, want = [], {}
            for it in items:
                if not it or geo_fresh(_DISTRICTS.get(it[0]), it[2]):
                    continue
                want[it[0]] = it
                if it[0] not in self._geo_pending:
                    new.append(it)
                    self._geo_pending.add(it[0])
            if front:
                moved = [q for q in self._geo_queue if q[0] in want]
                rest = [q for q in self._geo_queue if q[0] not in want]
                order = {k: i for i, k in enumerate(want)}
                self._geo_queue = sorted(new + moved, key=lambda q: order.get(q[0], 0)) + rest
            else:
                self._geo_queue.extend(new)
            if self._geo_queue and not self._geo_busy and not getattr(self, "_geo_paused", False):
                self._geo_busy = True
                threading.Thread(target=self._geo_worker, daemon=True).start()

    def _geo_bulk_items(self):
        """Все актуальные адреса всех вкладок с вакансиями; города с наибольшим числом вакансий — первыми."""
        vs = set()
        for m in ("Онлайн", "Оффлайн", "Дом Лента"):
            vs |= set(MODES[m]["vacancies"])
        items, seen = [], set()
        per_city = Counter()
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in vs:
                continue
            if (rec.get("book") == "Дом Лента"
                    and not (rec["cells"] and rec["cells"][0].strip().isdigit())):
                continue
            if not rec_active(rec):
                continue
            it = self._geo_item(extract_vacancy(rec))
            if it and it[0] not in seen:
                seen.add(it[0])
                items.append(it)
                per_city[it[0].split("|", 1)[0]] += 1
        items.sort(key=lambda it: -per_city[it[0].split("|", 1)[0]])
        return items

    def _geo_bulk_start(self):
        """Фоновая догрузка районов по ВСЕМ адресам (после загрузки базы)."""
        self._geo_bulk_scheduled = False
        if not self.records:
            return
        try:
            items = self._geo_bulk_items()
        except Exception:
            log("ОШИБКА списка адресов для районов", exc=True)
            return
        self._geo_total = len(items)
        self._geo_keys = {it[0] for it in items}
        self._geo_enqueue(items)
        self._geo_update_label()

    def _geo_update_label(self):
        try:
            total = getattr(self, "_geo_total", 0)
            if not total:
                self.lbl_geo.configure(text="")
                return
            with self._geo_lock:
                left = len(self._geo_queue)
            if getattr(self, "_geo_paused", False) and left:
                txt = f"Районы: пауза ({total - left}/{total})"
            elif left:
                txt = f"Районы: {total - left}/{total}"
            else:
                nodiv_c = cities_without_districts()
                miss = nodiv = 0
                for k in getattr(self, "_geo_keys", ()):
                    if district_display(_DISTRICTS.get(k)):
                        continue
                    if k.split("|", 1)[0] in nodiv_c:
                        nodiv += 1               # городу районы не положены — это не «не найдено»
                    else:
                        miss += 1
                txt = (f"Районы: {total - miss - nodiv}/{total - nodiv}" + (f" · не найдено {miss}" if miss else " ✓")
                       + (f" · без районов (города без деления): {nodiv}" if nodiv else ""))
            self.lbl_geo.configure(text=txt)
        except Exception:
            pass

    def _geo_toggle_pause(self, _e=None):
        self._geo_paused = not getattr(self, "_geo_paused", False)
        if self._geo_paused:
            self._geo_update_label()
        else:
            self._geo_bulk_start()

    def _geo_city_items(self, city_n, vac_sheets):
        items, seen = [], set()
        only = self.only_active.get()
        okey_tab = self._okey_tab()
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in vac_sheets:
                continue
            if only and not rec_active(rec):
                continue
            if _ev_entry(rec)[2]["city"] != city_n:
                continue
            k = extract_vacancy(rec)
            if okey_tab and not k.get("окей"):
                continue
            it = self._geo_item(k)
            if it and it[0] not in seen:
                seen.add(it[0])
                items.append(it)
        return items

    def _geo_worker(self):
        fails, done_n = 0, 0
        while True:
            with self._geo_lock:
                if (not self._geo_queue or fails >= 3
                        or getattr(self, "_geo_paused", False)):
                    self._geo_busy = False
                    break
                key, addr, city = self._geo_queue.pop(0)
            try:
                res = geocode_district(addr, city)
            except Exception:
                log("ОШИБКА определения района", exc=True)
                res = None
            if res is None:           # сбой сети: адрес вернётся в очередь, очередь не теряем
                with self._geo_lock:
                    self._geo_queue.append((key, addr, city))
                fails += 1
                time.sleep(2.0)
                continue
            with self._geo_lock:
                self._geo_pending.discard(key)
            fails = 0
            _DISTRICTS[key] = res
            done_n += 1
            if done_n % 10 == 0:
                save_districts()
            try:
                self.root.after(0, self._geo_progress)
            except Exception:
                pass
            time.sleep(0.1)
        save_districts()
        try:
            self.root.after(0, self._geo_done)
            if fails >= 3:            # сеть недоступна — повторим через минуту
                self.root.after(60000, self._geo_bulk_start)
        except Exception:
            pass

    def _district_names(self, city_n, vac_sheets):
        """Районы города из уже определённых (имена) и сколько адресов без района."""
        names, unknown = {}, 0
        only = self.only_active.get()
        okey_tab = self._okey_tab()
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in vac_sheets:
                continue
            _r0, k0, nn = _ev_entry(rec)
            if nn["city"] != city_n:
                continue
            if okey_tab and not k0.get("окей"):
                continue
            if only and not rec_active(rec):
                continue
            res = _DISTRICTS.get(nn["gk"])
            d = district_display(res) if res else ""
            if d:
                names.setdefault(norm(d), d)
            else:
                unknown += 1
        return sorted(names.values(), key=lambda x: x.lower()), unknown

    def _refresh_districts(self, vac_sheets=None):
        """Список в фильтре «Район»: районы города текущего поиска (когда город один)."""
        city = getattr(self, "_dist_city", "")
        mode = self._mode()
        if mode == "Купер":
            city = ""
        if not city:
            self.cb_dist.configure(values=["(сначала выберите город)"])
            return
        if vac_sheets is None:
            vac_sheets = set(MODES[mode]["vacancies"])
        names, unknown = self._district_names(city, vac_sheets)
        vals = ["(любой)"] + names
        if names and unknown:
            vals.append("(не определён)")
        if not names:
            vals.append("(определяю…)" if self._geo_busy else
                        ("(в городе нет деления на районы)" if city in cities_without_districts()
                         else "(районы не определились)"))
        self.cb_dist.configure(values=vals)


    def _geo_progress(self):
        try:                         # список районов пополняется по мере определения
            now = time.monotonic()
            if now - getattr(self, "_dist_ts", 0.0) > 2.0:
                self._dist_ts = now
                self._refresh_districts()
                self._geo_update_label()
                for i, rec in enumerate(self.vacancies[:MAX_RESULTS]):
                    self.tree_vac.set(str(i), "city", self._city_cell(extract_vacancy(rec)))
        except Exception:
            pass
        # населённый пункт для вакансии с «областью» вместо города мог только что определиться -> пересчёт ставки
        if getattr(self, "current_vac", None) is not None and self._key:
            try:
                c_ = norm(self._key.get("город", ""))
                if is_region_name(c_):
                    r_ = _DISTRICTS.get(_geo_key(c_, norm(self._key.get("адрес", ""))))
                    l_ = norm(r_.get("loc", "")) if isinstance(r_, dict) else ""
                    if l_ and l_ != self._key.get("_loc_used", ""):
                        self.on_vac_select()
                        return
            except Exception:
                pass
        # район выбранной вакансии мог только что определиться
        if getattr(self, "current_vac", None) is not None and self._key:
            self._key["район"] = self._district_label(self._key)
            self._refresh_key_labels()

    def _geo_done(self):
        self._geo_progress()
        try:
            self._refresh_districts()
        except Exception:
            pass
        for i, rec in enumerate(self.vacancies):
            try:
                self.tree_vac.set(str(i), "city", self._city_cell(extract_vacancy(rec)))
            except Exception:
                break
        self._geo_update_label()
        # если искали по району и ничего не было — повторяем поиск уже с районами
        if (self._mode() in ("Оффлайн", "Онлайн", "Дом Лента")
                and not self.vacancies and self.query.get().strip()):
            self.search_vacancies()

    def _district_summary(self, city_n, vac_sheets):
        cnt = {}
        only = self.only_active.get()
        okey_tab = self._okey_tab()
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in vac_sheets:
                continue
            if only and not rec_active(rec):
                continue
            if _ev_entry(rec)[2]["city"] != city_n:
                continue
            k = extract_vacancy(rec)
            if okey_tab and not k.get("окей"):
                continue
            d = district_short(self._district_of(k))
            if d:
                cnt[d] = cnt.get(d, 0) + 1
        if not cnt:
            return ""
        top = sorted(cnt.items(), key=lambda x: (-x[1], x[0]))[:8]
        return "районы: " + ", ".join(f"{d} ({n})" for d, n in top)

    def _update_job_choices(self, avail, narrowed):
        # Список должностей: пока введён адрес/город — сначала те, что есть по нему,
        # потом разделитель и остальные; адрес убрали — снова все должности.
        all_jobs = getattr(self, "_all_jobs", [])
        have = sorted((j for j in avail if j), key=lambda x: x.lower())
        if not narrowed or not have:
            vals = list(all_jobs)
        else:
            rest = [j for j in all_jobs if j not in set(have)]
            vals = have + ([JOB_DIVIDER] + rest if rest else [])
        self.cb_job.configure(values=vals)

    def _detect_city(self, qn, vac_sheets):
        # Город, названный в строке поиска («красноярск 9 мая»), чтобы не показывать улицы
        # вроде «Красноярская ул.» из других городов.
        sig = (self._mode(), self._data_sig)
        if getattr(self, "_city_sig", None) != sig:
            cs = set()
            for rec in self.records:
                if (rec["book"], rec["gid"]) in vac_sheets:
                    c = _ev_entry(rec)[2]["city"].strip()
                    if len(c) >= 3 and c != "город" and not re.search(r"\d", c):
                        cs.add(c)
            self._city_cache = sorted(cs, key=len, reverse=True)
            self._city_sig = sig
        for c in self._city_cache:
            if city_in_text(c, qn):
                return c
        return ""

    # ---------- таблицы: горизонтальная прокрутка, ширина столбцов ----------
    def _attach_hscroll(self, frame, tree, vsb, fill_col, weights=None):
        # Горизонтальная полоса; все столбцы НЕ растягиваются сами (иначе Tk сразу
        # возвращает ширину обратно, и столбец не удаётся потянуть мышью).
        tree.configure(yscrollcommand=vsb.set)
        hsb = ttk.Scrollbar(frame, orient="horizontal", command=tree.xview)
        hsb.grid(row=1, column=0, sticky="ew")
        tree.configure(xscrollcommand=hsb.set)

        # weights: авто-подгонка всех столбцов под ширину окна. Широкое окно — лишнее место
        # делится по весам; узкое — столбцы сжимаются (не меньше minwidth), чтобы вся
        # информация была видна без прокрутки вправо.
        base, mins = {}, {}
        if weights:
            for c in tree["columns"]:
                base[c] = int(tree.column(c, "width"))
                mins[c] = int(tree.column(c, "minwidth"))

        def fit_all(_e=None):
            try:
                cols = list(tree["columns"])
                avail = tree.winfo_width() - 4
                if avail < 100:
                    return
                sb_, sm_ = sum(base.values()), sum(mins.values())
                if avail >= sb_:
                    extra = avail - sb_
                    wsum = sum(weights.get(c, 0) for c in cols) or 1
                    widths = {c: base[c] + extra * weights.get(c, 0) / wsum for c in cols}
                elif avail > sm_:
                    t = (avail - sm_) / float(sb_ - sm_)
                    widths = {c: mins[c] + (base[c] - mins[c]) * t for c in cols}
                else:
                    widths = dict(mins)
                for c in cols:
                    tree.column(c, width=int(widths[c]))
                tree.xview_moveto(0)
            except tk.TclError:
                pass

        def fit(_e=None):
            # лишнее место справа отдаём одному столбцу; ручные изменения не трогаем
            if weights:
                return fit_all()
            try:
                total = sum(int(tree.column(c, "width")) for c in tree["columns"])
                free = tree.winfo_width() - total - 4
                if free > 0:
                    tree.column(fill_col, width=int(tree.column(fill_col, "width")) + free)
            except tk.TclError:
                pass
        tree.bind("<Configure>", fit, add="+")
        tree._fitstate = (base, mins, weights if weights is not None else {}, fit)

        def hwheel(e):
            lo = tree.xview()[0]
            tree.xview_moveto(max(0.0, min(1.0, lo + (-0.06 if e.delta > 0 else 0.06))))
            return "break"
        tree.bind("<Shift-MouseWheel>", hwheel)
        tree.bind("<Button-3>", lambda e, t=tree: self._tree_menu(e, t))

    def _tree_menu(self, e, tree):
        iid = tree.identify_row(e.y)
        if not iid:
            return
        tree.selection_set(iid)
        col = tree.identify_column(e.x)
        vals = [str(v) for v in tree.item(iid, "values")]
        try:
            cell = vals[int(col.lstrip("#")) - 1]
        except (ValueError, IndexError):
            cell = ""
        m = tk.Menu(self.root, tearoff=0)
        if tree is self.tree_vac:
            if col in self.VAC_COLS:
                self._vac_col = col
                self.root.after_idle(self._vac_mark)
            full = self._vac_full_values(iid)
            cname, cval = self._vac_cell(iid, col)
            if cname:
                m.add_command(label=f"Копировать: {cname}", command=lambda: self._clipboard(cval))
                m.add_separator()
            for name, key in self.VAC_COLS.values():
                m.add_command(label=f"Копировать {name.lower()}",
                              command=lambda v=full.get(key, ""): self._clipboard(v))
            m.add_separator()
            m.add_command(label="Копировать строку",
                          command=lambda: self._clipboard("\t".join(full.get(k, "") for _n, k in self.VAC_COLS.values())))
            m.add_command(label="Открыть вакансию в таблице", command=self.open_vac)
        else:
            m.add_command(label="Копировать ячейку", command=lambda: self._clipboard(cell))
            m.add_command(label="Копировать строку",
                          command=lambda: self._clipboard("\t".join(vals)))
        m.tk_popup(e.x_root, e.y_root)

    # колонка таблицы вакансий -> (название, ключ в extract_vacancy)
    VAC_COLS = {"#1": ("ТК", "тк"), "#2": ("Адрес", "адрес"), "#3": ("Город", "город"),
                "#4": ("Дивизион", "дивизион"), "#5": ("Должность", "должность"),
                "#6": ("ЧТС", "чтс"), "#7": ("График", "график")}

    def _vac_full_values(self, iid):
        """Полные значения строки (адрес — не сокращённый, как в таблице)."""
        try:
            return extract_vacancy(self.vacancies[int(iid)])
        except (ValueError, IndexError):
            return {}

    def _vac_cell(self, iid, col):
        name_key = self.VAC_COLS.get(col)
        if not name_key:
            return "", ""
        return name_key[0], str(self._vac_full_values(iid).get(name_key[1], "") or "")

    def _vac_click(self, e):
        """Один клик по ячейке: запоминаем столбец и рисуем на нём рамку."""
        tree = self.tree_vac
        if tree.identify_region(e.x, e.y) != "cell":
            return
        col = tree.identify_column(e.x)
        if col not in self.VAC_COLS:
            return
        self._vac_col = col
        tree.focus_set()
        self.set_status(f"Выбран столбец «{self.VAC_COLS[col][0]}» — Ctrl+C копирует его значение")
        self.root.after_idle(self._vac_mark)

    def _vac_shift_col(self, d):
        cols = list(self.VAC_COLS)
        cur = cols.index(self._vac_col) if self._vac_col in cols else 0
        self._vac_col = cols[max(0, min(len(cols) - 1, cur + d))]
        self._vac_mark()
        return "break"

    def _vac_mark(self):
        """Рамка вокруг выбранной ячейки (строка — выделенная, столбец — выбранный)."""
        tree = self.tree_vac
        sel = tree.selection()
        bb = tree.bbox(sel[0], self._vac_col) if (sel and self._vac_col) else ""
        if not bb:
            if self._vac_box_last is not None:
                for f in self._vac_box:
                    f.place_forget()
                self._vac_box_last = None
            return
        acc = THEMES.get(getattr(self, "theme_name", "Тёмная"), THEMES["Тёмная"])["accent"]
        sig = (bb, acc)
        if sig == self._vac_box_last:
            return
        self._vac_box_last = sig
        x, y, w, h = bb
        t = 2
        for f, (fx, fy, fw, fh) in zip(self._vac_box, (
                (x, y, w, t), (x, y + h - t, w, t), (x, y, t, h), (x + w - t, y, t, h))):
            f.configure(bg=acc)
            f.place(x=fx, y=fy, width=fw, height=fh)
            f.lift()

    def _vac_mark_loop(self):
        # следит за прокруткой/изменением размера — рамка остаётся на своей ячейке
        try:
            self._vac_mark()
        except tk.TclError:
            pass
        self.root.after(120, self._vac_mark_loop)

    def _has_exact_service(self, city_vars, usl, rate_sheets):
        # есть ли в таблицах почасовых ставок города строка с ТОЧНО такой услугой
        # (напр. «Табакошоп_Универсальная услуга») — тогда это самостоятельная услуга,
        # а не «РТЗ + кассир»
        u = norm_svc(usl)
        if not u or u == norm_svc(UNIVERSAL_TARIFF_SERVICE):
            return False
        fill = ""
        for r in self._sheet_rows(rate_sheets):
            if (r["book"], r["gid"]) not in rate_sheets or rate_kind(r) not in (
                    "цены оффлайн", "таблица1"):
                continue
            c = r["cells"]
            c0 = norm(c[0]).strip() if c else ""
            if c0:
                fill = c0
            if not self._city_ok(city_vars, fill):
                continue
            if any(norm_svc(x) == u for x in c[1:4] if x):
                return True
        return False

    def _kind_has_service(self, kind, city_vars, usl, rate_sheets):
        # есть ли в таблице этого вида строка с такой услугой для нашего города
        fill, usl_n = "", norm(usl)
        for r in self._sheet_rows(rate_sheets):
            if (r["book"], r["gid"]) not in rate_sheets or rate_kind(r) != kind:
                continue
            c = r["cells"]
            c0 = norm(c[0]).strip() if c else ""
            if c0:
                fill = c0
            if not self._city_ok(city_vars, fill):
                continue
            if any(x and len(x) > 6 and svc_score(usl_n, x) for x in c[1:4]):
                return True
        return False

    def _rtz_lookup(self, city_vars, tip_n, rate_sheets):
        # Лист РТЗ: город | тип ТК | ставка (0,28) | ... -> (строка, "0,28")
        fill = ""
        for r in self._sheet_rows(rate_sheets):
            if (r["book"], r["gid"]) not in rate_sheets or rate_kind(r) != "ртз":
                continue
            c = r["cells"]
            c0 = norm(c[0]).strip() if c else ""
            if c0:
                fill = c0
            if not self._city_ok(city_vars, fill):
                continue
            tip_row = normalize_tk(c[1]) if len(c) > 1 else ""
            if tip_n and tip_row and tip_row != tip_n:
                continue
            for x in c[2:]:
                v = numcell(x)
                if v:
                    return r, v
        return None, ""

    def _copy_field(self, key, title):
        self.copy(key)
        if (self._key.get(key) or "").strip() or key in ("комментарий",):
            self.set_status(f"✓ Скопировано: {title}")

    # ---------- Ctrl+C / Ctrl+V (работают и в русской раскладке) ----------
    def _paste_search(self, _e=None):
        # вставка в поиск: переносы строк и лишние пробелы превращаем в один пробел
        try:
            txt = self.root.clipboard_get()
        except tk.TclError:
            return "break"
        if len(txt) > 80 and not AVITO_URL_RE.search(txt):
            # вставили текст объявления целиком — достаём из него ВСЕ адреса
            cands = extract_addrs(txt)
            if cands:
                self._search_from_text(txt, cands)
                return "break"
        txt = clean_query(txt, lower=False)
        try:
            self.entry.delete("sel.first", "sel.last")
        except tk.TclError:
            pass
        self.entry.insert("insert", txt)
        self.on_key()
        return "break"

    def _on_ctrl_key(self, e):
        kc = e.keycode
        if kc == 90:                            # Z — вернуть удалённую запись (вкладка «Записи»)
            if self._leads_view and e.widget is self.leads_tree:
                self._leads_undo()
                return "break"
            return None
        if kc not in (65, 67, 86, 88):          # A, C, V, X — коды не зависят от раскладки
            return None
        w = e.widget
        try:
            cls = w.winfo_class()
        except Exception:
            return None
        latin = (e.keysym or "").lower() in ("a", "c", "v", "x")
        if cls in ("TEntry", "Entry", "TCombobox", "Text"):
            if latin:
                return None                      # английская раскладка — Tk справится сам
            ev = {65: "<<SelectAll>>", 67: "<<Copy>>", 86: "<<Paste>>", 88: "<<Cut>>"}[kc]
            w.event_generate(ev)
            return "break"
        try:
            if w.winfo_toplevel() is not self.root:
                return None
        except Exception:
            return None
        if self._leads_view and w is self.leads_tree:
            if kc == 67:
                self._leads_copy_links()
                return "break"
            if kc == 65:
                self.leads_tree.selection_set(self.leads_tree.get_children())
                return "break"
            return None
        if kc == 67:
            if w is self.tree_vac and self._vac_col:
                sel = w.selection()
                if sel:
                    name, val = self._vac_cell(sel[0], self._vac_col)
                    if name:
                        self._clipboard(val)
                        if val.strip():
                            self.set_status(f"✓ Скопировано: {name} — {val[:60]}")
                        return "break"
            if w in (self.tree_vac, self.tree_rate):
                sel = w.selection()
                if sel:
                    if w is self.tree_vac:           # без метки «●» в адресе
                        full = self._vac_full_values(sel[0])
                        self._clipboard("\t".join(str(full.get(k_, "")) for _n, k_ in self.VAC_COLS.values()))
                    else:
                        self._clipboard("\t".join(str(v) for v in w.item(sel[0], "values")))
                    return "break"
            self.copy_all()                      # иначе — вся информация о вакансии
            return "break"
        return None

    def reset_filters(self):
        # Сбрасывает всё: улицу/адрес, должность, город и услугу.
        for aid in (self._after_id, getattr(self, "_after_svc", None)):
            if aid:
                try:
                    self.root.after_cancel(aid)
                except Exception:
                    pass
        self._after_id = None
        self.f_job.set("")
        self.f_city.set("")
        self.f_service.set("(все услуги)")
        self.f_age.set("")
        self.f_dist.set("")
        self.query.set("")
        if self._mode() != "Купер":
            self.vacancies = []
            self.rates = []
            self.current_vac = None
            self.current_rate = None
            self._key = {}
            self.tree_rate.delete(*self.tree_rate.get_children())
            for lbl in self.key_labels.values():
                lbl.config(text="—")
        self.search_vacancies()
        self.entry.focus_set()

    def _on_filter_soon(self, *_):
        self._last_key = time.monotonic()
        if self._after_id:
            self.root.after_cancel(self._after_id)
        self._after_id = self.root.after(250, self.search_vacancies)

    def _update_filter_values(self):
        # Варианты должностей и городов из вакансий текущего режима.
        # В Купере — из строк тарифа (там фильтр идёт прямо по ставкам).
        mode = self._mode()
        if mode == "Купер":
            rate_sheets = set(MODES[mode]["rates"])
            jobs, cities = set(), set()
            for rec in self.records:
                if (rec["book"], rec["gid"]) not in rate_sheets:
                    continue
                city, role = rec.get("coop_city"), rec.get("coop_role")
                if role:
                    jobs.add(role)
                if city:
                    cities.add(city)
            log(f"Фильтры [{mode}]: должности {sorted(jobs)} | города {sorted(cities)}")
            self.cb_job.configure(values=sorted(jobs))
            self.cb_city.configure(values=sorted(cities))
            return
        vac_sheets = set(MODES[mode]["vacancies"])
        only = self.only_active.get()
        okey_tab = self._okey_tab()
        jobs, cities = set(), set()
        n_vac = n_active = 0
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in vac_sheets:
                continue
            if (rec.get("book") == "Дом Лента"
                    and not (rec["cells"] and rec["cells"][0].strip().isdigit())):
                continue
            n_vac += 1
            if only and not rec_active(rec):
                continue
            n_active += 1
            k = extract_vacancy(rec)
            if okey_tab and not k.get("окей"):
                continue
            if n_active == 1:
                log(f"Первый разбор [{mode}]: лист='{rec['sheet']}' gid={rec['gid']} "
                    f"строка {rec['row']} -> {k}")
                log(f"Шапка вакансий [{mode}]: "
                    f"{[(i, h) for i, h in enumerate(rec.get('header') or []) if str(h).strip()]}")
            if k.get("должность"):
                jobs.add(k["должность"].strip())
            if k.get("город"):
                cities.add(k["город"].strip())
        log(f"Фильтры [{mode}]: строк в листах вакансий {n_vac}, "
            f"активных {n_active}, должностей {len(jobs)}: {sorted(jobs)[:8]}…, "
            f"городов {len(cities)}: {sorted(cities)[:8]}…")
        self._all_jobs = sorted(jobs)
        self.cb_job.configure(values=self._all_jobs)
        self.cb_city.configure(values=sorted(cities))

        if mode == "Оффлайн":
            rsheets = set(MODES[mode]["rates"])
            us = set(OFFLINE_SERVICES)
            for rec in self.records:
                if (rec["book"], rec["gid"]) not in rsheets or rec["gid"] == OKEY_GID:
                    continue
                c = rec["cells"]
                v = ""
                hdr_row = rec.get("header") or []
                for i, h in enumerate(hdr_row):
                    if norm(str(h)).strip().startswith("услуг") and i < len(c):
                        v = c[i].strip()
                        break
                if not v:
                    if len(c) > 3 and norm(c[2]) in ("день", "ночь"):
                        v = c[3].strip()
                    elif len(c) > 2 and norm(c[2]) not in ("день", "ночь"):
                        v = c[2].strip()
                if v and len(v) <= 90 and re.search(r"[а-яё]", v, re.I):
                    us.add(v)
            self.cb_service.configure(values=["(все услуги)"] + sorted(us))
        # услуги, которые реально указаны у вакансий режима (для Оффлайн — вместе с тарифными)
        if mode in ("Оффлайн", "Дом Лента"):
            vs = set(MODES[mode]["vacancies"])
            have = set()
            for rec in self.records:
                if (rec["book"], rec["gid"]) in vs:
                    u = (extract_vacancy(rec).get("услуга") or "").strip()
                    if u and len(u) <= 90 and re.search(r"[а-яё]", u, re.I):
                        have.add(u)
            cur = set(self.cb_service.cget("values")) - {"(все услуги)"}
            self.cb_service.configure(
                values=["(все услуги)"] + sorted(cur | have if mode == "Оффлайн" else have))
        elif mode in ("Онлайн", "Купер"):
            self.cb_service.configure(values=["(все услуги)"])


    # ---------- поиск вакансий ----------
    def on_key(self, _event=None):
        self._last_key = time.monotonic()
        if self._after_id:
            self.root.after_cancel(self._after_id)
        self._after_id = self.root.after(250, self.search_vacancies)

    # ---------- ссылка на объявление Авито в строке поиска ----------
    def _avito_lookup(self, url):
        if getattr(self, "_avito_busy", False):
            return
        self._avito_busy = True
        self._avito_url = url
        self.set_status("Читаю объявление на Авито…")

        def work():
            try:
                res = fetch_avito(url)
            except Exception:
                log("Авито: ошибка разбора", exc=True)
                res = {"ok": False, "error": "не удалось разобрать объявление", "slug": "",
                       "desc_addr": "", "avito_loc": "", "city": ""}
            self.root.after(0, lambda: self._avito_done(res))
        threading.Thread(target=work, daemon=True).start()

    def _avito_done(self, res):
        self._avito_busy = False
        log(f"Авито: slug={res.get('slug')!r} город={res.get('city')!r} "
            f"описание={res.get('desc_addr')!r} расположение={res.get('avito_loc')!r} "
            f"ошибка={res.get('error')!r}")
        # город: из объявления, иначе по ссылке (krasnodar -> Краснодар)
        city = (res.get("city") or "").strip()
        if not city and res.get("slug"):
            self._detect_city("", set(MODES[self._mode()]["vacancies"]))   # собрать список городов
            city = slug_to_city(res["slug"], set(getattr(self, "_city_cache", [])))
        # улица: приоритет — «Адрес:» из текста вакансии (это адрес магазина), иначе «Расположение»
        desc, loc = res.get("desc_addr") or "", res.get("avito_loc") or ""
        addr = desc or loc
        if not (res.get("ok") and addr and street_query(addr)):
            self._avito_failed = getattr(self, "_avito_url", "")     # эту ссылку повторно не дёргаем
            # адреса нет — ссылку в поиске НЕ стираем, объясняем причину и что делать
            why = res.get("error") or "адрес не найден"
            self.set_status(
                f"Авито: {why}. Откройте объявление, скопируйте его текст (Ctrl+A, Ctrl+C) "
                f"и вставьте сюда (Ctrl+V) — адрес найду сам" + (f" · город: {city}" if city else ""))
            return
        self._search_by_address(addr, city, "из описания" if desc else "из поля «Расположение»",
                                other=loc if desc else "")
        if desc and loc and not self.vacancies and norm(street_query(loc)) != norm(street_query(desc)):
            self._search_by_address(loc, city, "из поля «Расположение»", other=desc)
            if not self.vacancies:         # и там пусто — возвращаем адрес из описания как главный
                self._search_by_address(desc, city, "из описания", other=loc)

    def _search_from_text(self, txt, cands):
        """Адрес из описания — главный, адрес из шапки объявления — запасной; пробуем по очереди,
        пока что-нибудь не найдётся, остальные адреса показываем в строке статуса."""
        self._detect_city("", set(MODES[self._mode()]["vacancies"]))
        cities = getattr(self, "_city_cache", [])
        low = norm(txt[:3000])
        src = {("desc", True): "из описания (после «Адрес:»)", ("desc", False): "из описания",
               ("top", True): "из шапки объявления", ("top", False): "из шапки объявления"}

        def city_for(addr):
            return next((c for c in cities if city_in_text(c, norm(addr))), "") or next(
                (c for c in cities if city_in_text(c, low)), "")

        def run(i, tried=""):
            c = cands[i]
            others = [x["addr"] for j, x in enumerate(cands) if j != i]
            extra = ("другие адреса в тексте: " + "; ".join(others[:3])) if others else ""
            if tried:
                extra = (tried + (" · " if extra else "")) + extra
            self._search_by_address(c["addr"], city_for(c["addr"]), src[(c["zone"], c["labeled"])],
                                   extra=extra)
        for i in range(len(cands)):
            run(i)
            if self.vacancies:
                return
        if len(cands) > 1:        # ни по одному не нашлось — показываем главный адрес и что пробовали
            run(0, "пробовал все адреса из текста, вакансий не нашёл")

    def _search_by_address(self, addr, city, source, other="", extra=""):
        if city:        # «Краснодар, Восточный обход, 19» — город из адреса убираем, нужна улица
            cn = norm(city).strip()
            kept = [p for p in addr.split(",")
                    if re.sub(r"(?i)^\s*(?:г\.?|город)\s*", "", norm(p)).strip() != cn]
            if kept:
                addr = ",".join(kept).strip()
        street = street_query(addr)
        self.f_job.set("")
        self.f_city.set("")
        self.f_service.set("(все услуги)")
        house = house_query(addr)
        q = " ".join(x for x in (city, street, house) if x)
        self.query.set(q)
        self.search_vacancies()
        if house and not self.vacancies:        # дом записан иначе — ищем без номера дома
            q = " ".join(x for x in (city, street) if x)
            self.query.set(q)
            self.search_vacancies()
        note = f"Адрес {source}: «{addr}» → ищу «{q}»"
        if other and norm(street_query(other)) != norm(street):
            note += f" (в «Расположении» Авито другой адрес: {other})"
        if extra:
            note += f" · {extra}"
        self.root.after(120, lambda: self.set_status(
            note + " · " + (self.status.cget("text") or "")))

    def _query_words(self):
        q = getattr(self, "_query_override", None) or self.query.get() or ""
        return clean_query(q).split()

    def _search_fallback(self):
        # Ничего не нашлось — пробуем «улица + дом», потом одну улицу (без «пр.», «ул.» и т.п.),
        # чтобы вставленный с Авито адрес находился так же, как введённый вручную.
        if self.vacancies or self._mode() == "Купер" or (self._loading and not self.records):
            return
        raw = self.query.get() or ""
        if not raw.strip() or AVITO_URL_RE.search(raw):
            return
        c = clean_query(raw)
        base = c.split()
        cands = []
        street, house = street_query(c), house_query(c)
        for q in (" ".join(x for x in (street, house) if x), street):
            q = (q or "").strip()
            if q and clean_query(q).split() != base and q not in cands:
                cands.append(q)
        for q in cands:
            self._query_override = q
            try:
                self._search_vacancies_impl()
            finally:
                self._query_override = None
            if self.vacancies:
                st = self.status.cget("text") or ""
                self.set_status(f"По «{raw.strip()}» пусто — показано по «{q}» · {st}")
                return
        # умные догадки: раскладка и опечатки. Работают только при пустой выдаче и всегда говорят, что исправлено
        try:
            smart = self._smart_candidates(c)
        except Exception:
            log("ОШИБКА умного поиска", exc=True)
            smart = []
        for q, why in smart:
            self._query_override = q
            try:
                self._search_vacancies_impl()
            finally:
                self._query_override = None
            if self.vacancies:
                st = self.status.cget("text") or ""
                self.set_status(f"По «{raw.strip()}» пусто — {why}, показано по «{q}» · {st}")
                return
        if cands or smart:                  # ничего не помогло: возвращаем обычную пустую выдачу и подсказки
            self._query_override = None
            self._search_vacancies_impl()

    def _search_vocab(self):
        """Слова из адресов, городов и должностей текущего режима — для исправления опечаток."""
        mode = self._mode()
        sig = (mode, self._data_sig)
        if getattr(self, "_vocab_sig", None) != sig:
            vac_sheets = set(MODES[mode]["vacancies"]) if mode in MODES else set()
            vocab = set()
            for rec in self.records:
                if (rec["book"], rec["gid"]) not in vac_sheets:
                    continue
                nn = _ev_entry(rec)[2]
                for part in (nn["addr"], nn["city"], nn["job"]):
                    vocab.update(re.findall(r"[а-я]{4,}", part))
            self._vocab, self._vocab_sig = vocab, sig
        return self._vocab

    def _smart_candidates(self, c):
        """Варианты запроса для пустой выдачи: [(запрос, пояснение)]."""
        out, seen = [], {c}
        sw = swap_layout(c)
        vocab = self._search_vocab()
        if sw and sw not in seen:
            out.append((sw, "похоже на английскую раскладку"))
            seen.add(sw)
        for src, tail in ((c, ""), (sw or "", " + раскладка")):
            if not src:
                continue
            fixed, ch = fix_typos(src.split(), vocab)
            if fixed:
                q = " ".join(fixed)
                if q not in seen:
                    out.append((q, "поправил опечатки (" + ", ".join(f"{a}→{b}" for a, b in ch) + ")" + tail))
                    seen.add(q)
        return out

    def search_vacancies(self):
        t0 = time.perf_counter()
        try:
            self._query_override = None
            self._search_vacancies_impl()
            self._search_fallback()
            if not self.vacancies and self._mode() != "Купер":
                self.tree_rate.delete(*self.tree_rate.get_children())
                self.rates = []
                self._finish_rates(None)
            self._explain_empty()
        finally:
            dt = time.perf_counter() - t0
            if dt > 0.3:
                log(f"Поиск вакансий занял {dt * 1000:.0f} мс")

    def _explain_empty(self):
        """Ничего не найдено — пишем, что именно скрыли фильтры «Возраст» / «Только актуальные»."""
        try:
            mode = self._mode()
            if mode == "Купер" or self.vacancies or not self.records:
                return
            if AVITO_URL_RE.search(self.query.get() or ""):
                return
            words = self._query_words()
            job_f = norm(self.f_job.get()).strip()
            if job_f.startswith("—"):
                job_f = ""
            city_f = norm(self.f_city.get()).strip()
            if not (words or city_f or job_f):
                return
            names_n = {norm(j).strip() for j in getattr(self, "_all_jobs", [])}
            age_txt = (self.f_age.get() or "").strip().lower()
            age_empty, age_f = False, None
            if age_txt and not age_txt.startswith("(любой"):
                if "не указан" in age_txt or "пуст" in age_txt:
                    age_empty = True
                else:
                    age_f = age_bucket(age_txt)
            age_on = age_empty or age_f is not None
            only = self.only_active.get()
            okey_tab = self._okey_tab()
            vac_sheets = set(MODES[mode]["vacancies"])
            n_inactive = n_age = 0
            reasons = Counter()
            for rec in self.records:
                if (rec["book"], rec["gid"]) not in vac_sheets:
                    continue
                if (rec.get("book") == "Дом Лента"
                        and not (rec["cells"] and rec["cells"][0].strip().isdigit())):
                    continue
                _r, k, nn = _ev_entry(rec)
                if not nn["city"] or nn["city"].startswith("город") or norm(k.get("тк", "")).strip() == "тк":
                    continue
                if okey_tab and not k.get("окей"):
                    continue
                if city_f and city_f not in nn["city"]:
                    continue
                if job_f and not job_filter_match(job_f, nn["job"], names_n):
                    continue
                if words and not all(w in nn["hay0"] for w in words):
                    continue
                if only and not rec_active(rec):
                    n_inactive += 1
                    st_ = (k.get("статус") or "").strip() or "пусто"
                    qt_ = (k.get("колво") or "").strip() or "пусто"
                    reasons[f"статус «{st_}», нужно: {qt_}"] += 1
                elif age_on:
                    ab = age_bucket(k.get("возраст", ""))
                    if (ab is not None) if age_empty else (ab != age_f):
                        n_age += 1
            parts = []
            if n_age:
                parts.append(f"{n_age} шт. скрыл фильтр «Возраст: {self.f_age.get()}» — выберите «(любой)»")
            if n_inactive:
                top = "; ".join(f"{t} — {n}" for t, n in reasons.most_common(3))
                parts.append(f"{n_inactive} шт. скрыто как неактуальные ({top}); "
                             f"«Настройки → Только актуальные»")
            if parts:
                msg = "Ничего не показано, но по запросу вакансии есть: " + " · ".join(parts)
                log("Пустой поиск: " + msg)
                self.set_status(msg)
        except Exception:
            log("ОШИБКА объяснения пустого поиска", exc=True)

    def _search_vacancies_impl(self):
        if self._loading and not self.records:
            self.set_status("База ещё загружается, подождите несколько секунд…")
            return
        mode = self._mode()
        mu = AVITO_URL_RE.search(self.query.get() or "")
        if mu:
            if mu.group(0) == getattr(self, "_avito_failed", ""):
                return          # с этой ссылкой уже не вышло; Enter — повторить
            self._avito_lookup(mu.group(0))
            return
        if mode == "Купер":
            self.show_all_rates_for_mode()
            return

        self.tree_vac.delete(*self.tree_vac.get_children())
        self.vacancies = []
        words = self._query_words()
        if self.f_job.get().startswith("—"):      # выбрали разделитель списка — сбрасываем
            self.f_job.set("")
        job_f = norm(self.f_job.get()).strip()
        city_f = norm(self.f_city.get()).strip()
        svc_f = norm(self.f_service.get()).strip()
        if svc_f.startswith("(") or mode not in ("Оффлайн", "Дом Лента"):
            svc_f = ""       # «(все услуги)»; в Онлайне у вакансий услуги нет
        age_txt = (self.f_age.get() or "").strip().lower()
        age_f, age_empty = None, False
        if age_txt and not age_txt.startswith("(любой"):
            if "не указан" in age_txt or "пуст" in age_txt:
                age_empty = True
            else:
                age_f = age_bucket(age_txt)
        age_on = age_empty or age_f is not None
        names_n = {norm(j).strip() for j in getattr(self, "_all_jobs", [])}
        # В строке поиска написали название должности («повар», «кассир», «ртз») — это то же самое,
        # что выбрать её в фильтре: находим её и её варианты, но не «помощника повара».
        if words and not job_f and names_n:
            for n_ in range(min(3, len(words)), 0, -1):
                done_ = False
                for i_ in range(len(words) - n_ + 1):
                    ph_ = " ".join(words[i_:i_ + n_])
                    if len(ph_) >= 3 and ph_ in names_n:
                        job_f = ph_
                        words = words[:i_] + words[i_ + n_:]
                        done_ = True
                        break
                if done_:
                    break
        _ds = norm(self.f_dist.get() or "").strip()
        dist_typed = bool(_ds) and not _ds.startswith("(")
        if (not words and not job_f and not city_f and not svc_f and not age_on and not dist_typed
                and not self._okey_tab()):
            self._update_job_choices(set(), False)
            self.set_status("Введите улицу, город или выберите должность")
            return

        vac_sheets = set(MODES[mode]["vacancies"])
        only = self.only_active.get()
        show_gray = only and self.show_inactive.get()      # неактуальные показываем серым в конце
        okey_tab = self._okey_tab()
        scored = []  # (score, rec)

        # город из строки поиска определяем сами; если по нему пусто — ищем как раньше
        hit = self._detect_city(" ".join(words), vac_sheets) if words else ""
        left = [w for w in words if w not in set(hit.split())] if hit else words
        # фильтр «Район»: можно выбрать из списка или напечатать часть названия («совет», «центр»).
        # Действует в городе поиска; если город не определился — по всем городам в выдаче.
        dist_on, dist_none, dist_pat, dist_city = False, False, "", ""
        dsel = norm(self.f_dist.get() or "").strip()
        if dsel:
            dist_city = (hit or (self._detect_city(city_f, vac_sheets) if city_f else "")
                         or getattr(self, "_dist_city", ""))
            if dsel.startswith("(не определ"):
                dist_on, dist_none = bool(dist_city), True
            elif not dsel.startswith("("):
                dist_on, dist_pat = True, dsel
        scored = []
        # сначала строгий поиск (слова с начала слов в адресе/городе/должности/услуге/ТК),
        # и только если ничего нет — мягкий (часть слова), чтобы «ул» не находилось в «бул.»
        for loose, restrict in [(lz, rs) for lz in (False, True)
                                for rs in ([hit, ""] if hit else [""])]:
            scored = []  # (score, rec)
            avail = set()    # должности, которые есть по этому адресу/городу
            wuse = left if restrict else words
            rxs = ([re.compile(r"(?<!\w)" + re.escape(w)) for w in wuse]
                   if (wuse and not loose) else [])
            for rec in self.records:
                if (rec["book"], rec["gid"]) not in vac_sheets:
                    continue
                # Дом Лента: шапка и мусорные строки не участвуют
                if (rec.get("book") == "Дом Лента"
                        and not (rec["cells"] and rec["cells"][0].strip().isdigit())):
                    continue
                _r, k, nn = _ev_entry(rec)
                if okey_tab and not k.get("окей"):
                    continue
                city = nn["city"]
                if restrict and city != restrict:
                    continue
                gray = bool(only and not rec_active(rec))
                if gray and not show_gray:
                    continue
                addr, job = nn["addr_s"], nn["job"]

                # фильтр по городу
                if city_f and city_f not in city:
                    continue
                # текст — ищем по адресу, городу, должности, услуге, ТК, дивизиону, району
                dres = _DISTRICTS.get(nn["gk"])
                dtext = norm(f"{(dres or {}).get('d', '')} {(dres or {}).get('s', '')}") if dres else ""
                if wuse:
                    hay = nn["hay0"] + (" " + dtext if dtext else "")
                    if loose:
                        ok_w = all(w in hay for w in wuse)
                    else:
                        ok_w = all(rx.search(hay) for rx in rxs)
                    if not ok_w:
                        continue
                # запоминаем, какие должности есть по адресу (до фильтра по должности)
                avail.add((k.get("должность") or "").strip())
                # фильтр по должности (выпадающий список, подстрока)
                if job_f and not job_filter_match(job_f, job, names_n):
                    continue
                # возраст соискателя: вакансия подходит, если её минимум не выше; не указан — показываем
                if age_on:
                    ab = age_bucket(k.get("возраст", ""))
                    if age_empty:
                        if ab is not None:
                            continue
                    elif ab != age_f:
                        continue
                # фильтр по услуге вакансии (можно выбрать из списка или напечатать часть названия)
                if svc_f:
                    canon_ = match_offline_service(k.get("услуга", "")) if mode == "Оффлайн" else ""
                    if (svc_f not in nn["usl_s"] and svc_f not in nn["usl"]
                            and svc_f not in norm(canon_)):
                        continue

                # фильтр по району (определяется по адресу через карту)
                if dist_on:
                    if dist_city and city != dist_city:
                        continue
                    dn_ = norm(district_display(dres)) if dres else ""
                    if dist_none:
                        if dn_:
                            continue
                    elif dist_pat not in dn_:
                        continue

                # Чем выше score — тем выше в списке
                score = 0
                # все слова в адресе — лучший результат
                if all(w in addr for w in wuse):
                    score += 100
                # хотя бы одно слово в адресе
                score += sum(10 for w in wuse if w in addr)
                # слово в городе
                score += sum(5 for w in wuse if w in city)
                # слово в должности
                score += sum(3 for w in wuse if w in job)
                # слово в названии района
                score += sum(8 for w in wuse if w in dtext)

                scored.append((score - 1000000 if gray else score, rec))      # серые — всегда ниже актуальных
            if scored:
                break

        self._update_job_choices(avail, bool(words or city_f or svc_f))

        # город известен (из строки или фильтра) — определяем районы его адресов в фоне
        scope_city = hit or (self._detect_city(city_f, vac_sheets) if city_f else "")
        if scope_city:
            self._geo_enqueue(self._geo_city_items(scope_city, vac_sheets), front=True)

        # сначала самые релевантные
        scored.sort(key=lambda x: -x[0])
        self.vacancies = [rec for _, rec in scored[:MAX_RESULTS]]

        # город для списка районов: названный/выбранный или единственный в результатах
        dscope = scope_city
        if not dscope and self.vacancies:
            cs_ = {_ev_entry(r_)[2]["city"] for r_ in self.vacancies}
            if len(cs_) == 1:
                dscope = next(iter(cs_))
                self._geo_enqueue(self._geo_city_items(dscope, vac_sheets), front=True)
                self._geo_enqueue([self._geo_item(extract_vacancy(r_)) for r_ in self.vacancies[:60]], front=True)
        self._dist_city = dscope
        self._refresh_districts(vac_sheets)

        for i, rec in enumerate(self.vacancies):
            k = extract_vacancy(rec)
            _tags = (("okey",) if k.get("окей") else ())
            if show_gray and not rec_active(rec):
                _tags = ("inactive",)
            self.tree_vac.insert("", "end", iid=str(i), values=self._vac_row_values_rec(rec, k), tags=_tags)

        extra = "+" if len(self.vacancies) >= MAX_RESULTS else ""
        filt = " (актуальные)" if only else ""
        if show_gray:
            n_gray = sum(1 for r_ in self.vacancies if not rec_active(r_))
            filt = f" (актуальные; серым — неактуальные: {n_gray})" if n_gray else " (актуальные)"
        fparts = []
        if job_f:
            fparts.append("должность")
        if city_f:
            fparts.append("город")
        if age_on:
            fparts.append("возраст " + ("не указан" if age_empty else age_f))
        if dist_on:
            fparts.append("район")
        ffilt = (" + фильтр: " + "+".join(fparts)) if fparts else ""
        st = f"Найдено: {len(self.vacancies)}{extra}{filt}{ffilt}"
        if scope_city:
            summ = self._district_summary(scope_city, vac_sheets)
            if summ:
                st += " · " + summ
            if self._geo_busy:
                st += " · определяю районы…"
        elif not self.vacancies and self._geo_busy:
            st += " · районы ещё определяются"
        self.set_status(st)
        children = self.tree_vac.get_children()
        if children:
            self.tree_vac.selection_set(children[0])
            self.tree_vac.focus(children[0])

    def search_rates_direct(self):
        self.tree_rate.delete(*self.tree_rate.get_children())
        self.rates = []
        words = self._query_words()
        job_f = norm(self.f_job.get()).strip()
        city_f = norm(self.f_city.get()).strip()
        mode = self._mode()
        rate_sheets = set(MODES[mode]["rates"])
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in rate_sheets:
                continue
            if job_f and job_f not in rec["search"]:
                continue
            if city_f and city_f not in rec["search"]:
                continue
            if not words or all(w in rec["search"] for w in words):
                self.rates.append(rec)
                if len(self.rates) >= MAX_RESULTS:
                    break
        for i, rec in enumerate(self.rates):
            self.tree_rate.insert("", "end", iid=str(i),
                                  values=("Купер", "", rec["text"][:140]))
        fparts = []
        if job_f:
            fparts.append("должность")
        if city_f:
            fparts.append("город")
        ffilt = (" + фильтр: " + "+".join(fparts)) if fparts else ""
        self.set_status(f"Тарифов: {len(self.rates)}{ffilt}")

    def _match_online_job(self, job):
        # Ключ фильтра тарифов для должности (Онлайн) или None.
        for key in ONLINE_JOB_TO_RATES:
            if key in job:
                return key
        return None

    def _allowed_rate_sheets(self, job):
        # Нормализованные подстроки имён таблиц, разрешённых для должности.
        key = self._match_online_job(job)
        if key is None:
            return []
        return ONLINE_JOB_TO_RATES[key]

    def _header_level(self, h):
        # Номер уровня из заголовка колонки ('1', '5ур', 'Ур. 2', ...) или 0.
        hn = norm(str(h)).replace(" ", "").replace(".", "")
        hn = hn.replace("уровень", "ур").replace("уров", "ур")
        m = re.fullmatch(r"(?:ур)?(\d{1,2})(?:ур)?", hn)
        return int(m.group(1)) if m else 0

    def _find_level_rate(self, rec, cells, lvl):
        # Ставка для уровня lvl: сначала по шапке листа, потом по позиции.
        if lvl < 1:
            return ""
        # 1) по шапке: заголовок колонки = номер уровня (ищем после колонки услуги)
        header = rec.get("header", [])
        for i in range(4, len(header)):
            if self._header_level(header[i]) == lvl:
                if i < len(cells) and cells[i].strip():
                    return cells[i].strip()
        # 2) по позиции: после услуги (col 3) идут уровни 1,2,3...
        idx = 4 + lvl - 1
        if idx < len(cells) and cells[idx].strip():
            return cells[idx].strip()
        return ""

    def _peak_level_rate(self, rec, lvl):
        # Ставка за пик для уровня lvl: строка вида 'штука;1,65 1ур;226,15 2ур;248,46 ...'.
        if lvl < 1:
            return ""
        text = " ".join(str(c) for c in rec.get("cells", []))
        for num, val in re.findall(r"(\d+)\s*ур\s*;\s*([0-9]+[.,]?[0-9]*)", norm(text)):
            if int(num) == lvl:
                return val
        return ""

    def _peak_row_value(self, rec, lvl):
        # Ставка за пик из строки. Два формата:
        # 1) с уровнями: 'ГМ | штука;1,65 1ур;226,15 ... 5ур;330,77' -> ставка нужного уровня;
        # 2) плоский: 'ГМ | 141' -> просто число (тариф за пик без уровней).
        # Формат с уровнями приоритетнее; если уровней нет, берём первое чистое число
        # в ячейках после типа ТК.
        v = self._peak_level_rate(rec, lvl)
        if v:
            return v
        for c in rec.get("cells", [])[2:8]:
            s = (c or "").strip().replace("\u00a0", " ").replace(" ", "")
            if s and re.fullmatch(r"[0-9]+([.,][0-9]+)?", s):
                return s
        return ""

    def _svc_match(self, vac_svc, usluga):
        # Совпадение услуги из листа потребности со строкой тарифа (в любую сторону).
        if not vac_svc:
            return False
        return vac_svc in usluga or usluga in vac_svc

    def _rtz_rate(self, rec):
        # Числовая ставка из строки листа РТЗ (последнее число в строке).
        vals = []
        for c in rec.get("cells", []):
            s = (c or "").strip().replace("\u00a0", "").replace(" ", "")
            if s and re.fullmatch(r"[0-9]+([.,][0-9]+)?", s):
                vals.append(s.replace(",", "."))
        return vals[-1] if vals else ""

    # ---------- Дом Лента: ставка по услуге ----------
    def _is_header_row(self, cells):
        lv = [self._header_level(c) for c in cells]
        lv = [x for x in lv if x]
        return len(lv) >= 2 and lv[:2] == [1, 2]

    def _dom_value(self, cells, usl_i, lv_cols, hour_col, lvl):
        def num(i):
            c = cells[i].strip() if i is not None and 0 <= i < len(cells) else ""
            return c if re.search(r"\d", c) else ""
        if lv_cols:
            if lvl in lv_cols:
                return num(lv_cols[lvl])          # строго колонка нужного уровня
            if lvl == 0:                          # ЧТС в вакансии не указан
                v = num(lv_cols[min(lv_cols)])
                if v:
                    return v
            else:
                return ""                         # такого уровня в таблице нет
        v = num(hour_col)
        if v:
            return v
        for i in range(usl_i + 1, len(cells)):
            c = cells[i].strip()
            if re.fullmatch(r"[\d\s\u00a0]+(?:[.,]\d+)?", c):
                return c
        return ""

    def _dom_lookup(self, city, usl, vid, lvl, rate_sheets, address=""):
        # Тариф 'ДОМ ЛЕНТА' строго: город + услуга (+ вид услуги) + уровень ЧТС.
        # Возвращает (строки, значение, город_тарифа, взят_по_области).
        # Если города нет в тарифах — смотрим область из адреса (DOM_REGION_TO_CITY);
        # ставки других городов никогда не подмешиваются.
        query = (usl or vid or "").strip()
        rows = []
        fill, lvcols, hourcol, citycol = {}, {}, {}, {}
        for r in self._sheet_rows(rate_sheets):
            key = (r["book"], r["gid"])
            if key not in rate_sheets:
                continue
            cells = r["cells"]
            is_hdr = self._is_header_row(cells)
            if is_hdr:
                cols = {}
                for i, c in enumerate(cells):
                    n = self._header_level(c)
                    if n:
                        cols.setdefault(n, i)
                lvcols[key] = cols
            for i, c in enumerate(cells):
                cn = norm(c).strip()
                if cn == "город":
                    citycol[key] = i
                elif "почас" in cn or "в час" in cn:
                    hourcol[key] = i
            ci = citycol.get(key, 0)
            c0 = cells[ci].strip() if ci < len(cells) else ""
            if c0:
                fill[key] = c0
            eff = norm(fill.get(key, ""))
            rows.append((r, eff, dict(lvcols.get(key, {})), hourcol.get(key), is_hdr))

        def in_city(c, r, eff):
            return city_in_text(c, eff) or city_in_text(c, r["search"])

        cands = [(city, False)]
        addr_n = norm(address or "")
        for region, tcity in DOM_REGION_TO_CITY.items():
            if region in addr_n:
                cands.append((tcity, True))
        target, via_region = "", False
        for cand, via in cands:
            if cand and any(not h and in_city(cand, r, eff) for r, eff, _, _, h in rows):
                target, via_region = cand, via
                break
        if not target or not query:
            return [], "", target, via_region

        cand_rows = []
        for r, eff, lv_cols, hcol, is_hdr in rows:
            if is_hdr or not in_city(target, r, eff):
                continue
            best, usl_i = 0, -1
            for i, c in enumerate(r["cells"]):
                c = c.strip()
                if not c or re.fullmatch(r"[\d\s\u00a0.,%]+", c):
                    continue
                sc = svc_score(query, c)
                if sc > best:
                    best, usl_i = sc, i
            if best:
                cand_rows.append((best, r, usl_i, lv_cols, hcol))
        if not cand_rows:
            return [], "", target, via_region
        top = max(c[0] for c in cand_rows)
        cand_rows = [c for c in cand_rows if c[0] == top]
        if usl and vid:
            v = [c for c in cand_rows
                 if any(svc_score(vid, x) for x in c[1]["cells"] if x.strip())]
            if v:
                cand_rows = v
        vals = []
        for sc, r, usl_i, lv_cols, hcol in cand_rows:
            v = self._dom_value(r["cells"], usl_i, lv_cols, hcol, lvl)
            if v and v not in vals:
                vals.append(v)
        return [c[1] for c in cand_rows], " | ".join(vals), target, via_region

    # ---------- выбор вакансии -> тарифы + авто-ставка ----------
    def _info_fallback(self):
        job = (self._key.get("должность") or "").strip()
        return ("Подойдите на стойку информации, сообщите, что на собеседование от компании "
                "«Точно в срок»" + (f" на должность «{job}»." if job else "."))

    def _comment_level_note(self, lvl, rows, rec=None):
        # В комментарии работодатель мог написать другой уровень оплаты (новый, с опытом/без,
        # для мужчин/женщин, с какой-то даты), чем ЧТС в таблице. Считаем ставку и по этим уровням.
        text = self._key.get("комментарий", "")
        items = comment_level_items(text)
        direct = comment_rate_items(text)
        lines = []
        if items and not (len(items) == 1 and items[0][0] == lvl):
            rec = rec or self.current_vac
            for L, hint in items:
                val, src = "", ""
                if rec is not None and L != lvl:
                    val, src = self._rate_for_level(rec, L)
                    val = clean_rate(val)
                if not val and rows and L <= 5:
                    try:
                        val = clean_rate(self._offline_row_rate(rows[0], L))
                    except Exception:
                        val = ""
                if L == lvl and not val:
                    val = clean_rate(self._key.get("ставка", ""))
                lines.append(f"{L} ур" + (f" ({hint})" if hint else "")
                             + (f" → {val}" if val else (" → нет в таблице" if L > 5 else ""))
                             + (f" [{src}]" if src and val else "")
                             + (" (как в ЧТС)" if L == lvl else ""))
        if direct:
            lines.append("в комментарии ставка: " + ", ".join(f"{v} р/ч" for v in direct))
        for w in comment_level_words(text):
            lines.append("в комментарии: " + w)
        if not lines:
            return ""
        return "\n".join(lines) + (f"\n[в таблице ЧТС: {lvl}]" if items else "")

    _OPT_KEYS = {"дивизион", "район", "услуга", "тип_тк", "юрлицо", "чтс", "колво", "ур_комм", "возраст",
                "доход", "новое", "выплаты", "нп"}

    def _reshow_key_rows(self):
        """После смены вкладки вернуть все строки карточки (в Купере часть была скрыта), пустыми."""
        gap = getattr(self, "_key_gap", 1)
        for key, lbl in self.key_labels.items():
            lbl.config(text="—")
            lbl.grid(pady=gap)
            self.key_titles[key].grid(pady=gap)

    def _cooper_card(self):
        """В Купере вакансий нет — в карточке остаётся одна строка «Выплаты»."""
        if self._mode() != "Купер":
            return
        v = self._payout_value()
        self._key = {"выплаты": v} if v else {}
        self._refresh_key_labels()

    def _cooper_copy(self):
        parts = []
        cr = getattr(self, "current_rate", None)
        if cr and cr.get("text"):
            parts.append(str(cr["text"]).strip())
        pl = self._payout_text()
        if pl:
            parts.append(pl)
        self._clipboard("\n".join(parts))

    def _refresh_key_labels(self):
        cooper = self._mode() == "Купер"
        for key, lbl in self.key_labels.items():
            if cooper and key != "выплаты":
                lbl.grid_remove()
                self.key_titles[key].grid_remove()
                continue
            val = self._key.get(key, "")
            if key == "график" and not (val or "").strip():
                val = "график работы обсуждается на собеседовании"
            if key == "комментарий" and not (val or "").strip():
                val = COMMENT_FALLBACK
            if key == "доп_инфо" and not (val or "").strip() and self._key:
                val = self._info_fallback()
            if key == "ур_комм":
                lbl.config(style="KeyWarn.TLabel" if val else "Key.TLabel")
            if key == "доход":
                lbl.config(style="KeyMuted.TLabel")
            if key == "возраст":
                v_ = (val or "").strip()
                n_ = age_min(v_)
                val = v_ if n_ is not None and 12 <= n_ <= 70 else ""      # не «приоритет» и не мусор
            if key == "юрлицо":
                is_ok = bool(self._key.get("окей"))
                lbl.config(style="KeyOkey.TLabel" if is_ok else "Key.TLabel")
                self.key_titles[key].config(style="KeyOkeyTitle.TLabel" if is_ok else "KeyTitle.TLabel")
                if is_ok and (val or "").strip():
                    val = f"{val}   ● ОКЕЙ"
            val = tidy_text(val)
            lbl.config(text=val if val else "—")
            # пустые необязательные строки прячем — остальное поднимается выше и влезает в окно
            if key in self._OPT_KEYS and not val and self._key:
                lbl.grid_remove()
                self.key_titles[key].grid_remove()
            else:
                gap = getattr(self, "_key_gap", 1)
                lbl.grid(pady=gap)
                self.key_titles[key].grid(pady=gap)

    def _service_table_kind(self, vac_usl, job, svc_sel):
        """Таблица ставки, назначенная услуге в настройках ('' — авто по ЧТС).
        Работает только для включённых галочкой услуг."""
        if getattr(self, "_force_kind", ""):
            return self._force_kind
        def setting(name):
            var = self.svc_vars.get(name)
            if var is not None and not var.get():
                return ""
            return TABLE_TO_KIND.get(self.svc_tables[name].get(), "")
        other = TABLE_TO_KIND.get(self.svc_tables[OTHER_SVC].get(), "")
        vac_usl = (vac_usl or "").strip()
        if vac_usl:
            best, best_sc = None, 0
            for name in OFFLINE_SERVICES:
                sc = svc_score(vac_usl, name)
                if sc > best_sc:
                    best, best_sc = name, sc
            return setting(best) if best and best_sc >= 2 else other
        if svc_sel:
            for name in OFFLINE_SERVICES:
                if svc_sel in norm(name):
                    return setting(name)
        for job_keys, svc_keys in OFFLINE_JOB_TO_SERVICE:
            if any(jk in job for jk in job_keys):
                kinds = {setting(n) for n in OFFLINE_SERVICES
                         if self.svc_vars[n].get()
                         and any(sk in norm(n) for sk in svc_keys)}
                return kinds.pop() if len(kinds) == 1 else ""
        return other

    def _chts_kind(self, chts, lvl):
        # Какая таблица почасовой ставки нужна по записи ЧТС в вакансии:
        #   "1", "2", "3"        -> Лента Оффлайн/Пикеры ЯС ("таблица1")
        #   "1 ур", "2 уровень"  -> Лента Цены ОФФЛАЙН (оригинал) ("цены оффлайн")
        t = norm(chts or "")
        if not t.strip() or lvl < 1:
            return ""
        return "цены оффлайн" if re.search(r"(?<![а-яa-z])ур", t) else "таблица1"

    # ---------- курьеры (Онлайн): вело и авто ----------
    def _sheet_header(self, r):
        # Настоящая шапка листа: ищем строку со словом «Город» среди первых строк
        # (в «Вело лента» первая строка — объединённый заголовок «Тариф исполнителя»).
        if getattr(self, "_hdr_sig", None) is not self.records:
            self._hdr_cache = {}
            self._hdr_sig = self.records
        key = (r["book"], r["gid"])
        if key not in self._hdr_cache:
            hdr = r.get("header") or []
            for x in self.records:
                if (x["book"], x["gid"]) == key and x["row"] <= 10 and any(
                        norm(c).strip() == "город" for c in x["cells"]):
                    hdr = x["cells"]
                    break
            self._hdr_cache[key] = hdr
        return self._hdr_cache[key]

    def _courier_blocks(self, r):
        # Строка листа может содержать несколько таблиц рядом (ГМ слева, СМ справа):
        # каждая начинается с колонки «Город». Колонки находим по шапке.
        hn = [norm(str(h)).strip() for h in self._sheet_header(r)]
        cells = r["cells"]
        starts = [i for i, h in enumerate(hn) if h == "город"] or [0]
        blocks = []
        for bi, st in enumerate(starts):
            en = starts[bi + 1] if bi + 1 < len(starts) else max(len(hn), len(cells))
            cols = {}
            for i in range(st, min(en, len(hn))):
                h = hn[i].replace(" ", "")
                if not h:
                    continue
                if h == "город":
                    cols["city"] = i
                elif h.startswith("формат") or h in ("тип", "типтк"):
                    cols.setdefault("fmt", i)
                elif h.startswith("дивизион"):
                    cols["div"] = i
                elif h.startswith("зачас"):
                    cols["hour"] = i
                elif "забор" in h:
                    cols["pickup"] = i
                elif "доставк" in h:
                    cols["delivery"] = i
                elif h.startswith("зазаказ"):
                    cols["order"] = i
                elif "доплата" in h:
                    cols["km_rate"] = i
                elif "квота" in h:
                    cols["km_quota"] = i
                elif "20-40" in h:
                    cols["w1"] = i
                elif "40-75" in h:
                    cols["w2"] = i
                elif h.startswith("свыше"):
                    cols["w3"] = i
                elif h == "кгт":
                    cols["kgt"] = i

            def c(k):
                i = cols.get(k)
                return cells[i].strip() if i is not None and i < len(cells) else ""
            city = c("city")
            if not city:
                continue
            fmt = c("fmt")
            blocks.append({
                "city": city, "city_n": norm(city),
                "fmt": normalize_tk(fmt) if fmt else "", "div": c("div"),
                **{k: c(k) for k in ("hour", "order", "pickup", "delivery", "w1", "w2",
                                     "w3", "kgt", "km_rate", "km_quota")}})
        return blocks

    @staticmethod
    def _fnum(v):
        t = clean_rate(v)
        try:
            return float(t.replace(",", ".")) if t else None
        except ValueError:
            return None

    @staticmethod
    def _fmt(x):
        return f"{x:.2f}".rstrip("0").rstrip(".").replace(".", ",")

    def _courier_text(self, kind, b):
        # Вело: 1 ставка (час) и 2 ставка (заказ).
        # Авто: за доставку заказа + за вес + за километраж (если квота км > 0).
        if kind == "вело":
            parts = []
            hour, order = clean_rate(b["hour"]), clean_rate(b["order"])
            if hour:
                parts.append(f"1 ставка (час): {hour}")
            if order:
                parts.append(f"2 ставка (заказ): {order}")
            return "  |  ".join(parts)
        parts = []
        hr_, pk_ = self._fnum(b.get("hour")), self._fnum(b.get("pickup"))
        if hr_ and hr_ > 0:
            parts.append(f"за час: {clean_rate(b['hour'])}")
        if pk_ and pk_ > 0:
            parts.append(f"за забор заказа: {clean_rate(b['pickup'])}")
        dlv = clean_rate(b["delivery"])
        if dlv:
            parts.append(f"за доставку: {dlv}")
        wts = [f"{lbl} {clean_rate(b[k])}" for lbl, k in
               (("20-40 кг", "w1"), ("40-75 кг", "w2"), ("свыше 75 кг", "w3"))
               if clean_rate(b[k])]
        if wts:
            parts.append("вес: " + ", ".join(wts))
        q, rate = self._fnum(b["km_quota"]), self._fnum(b["km_rate"])
        if rate and q is not None:
            if q > 0:
                n = q + 1       # первый километр сверх квоты
                parts.append(f"км: квота {self._fmt(q)} км, далее {self._fmt(rate)} × км "
                             f"(за {self._fmt(n)} км = {self._fmt(rate)} × {self._fmt(n)} = "
                             f"{self._fmt(rate * n)})")
            else:               # квота 0 — доплата начисляется за каждый километр
                parts.append(f"км: квота 0 — {self._fmt(rate)} за каждый км")
        return "  |  ".join(parts)

    def _city_ok(self, city_vars, text):
        return any(city_in_text(c, text) for c in city_vars)

    def _rate_service_name(self, rrec):
        """Услуга строки тарифа (по шапке таблицы) — чтобы было видно, по какой услуге ставка."""
        try:
            cells = rrec.get("cells") or []
            col_map = {}
            for i, h in enumerate(rrec.get("header") or []):
                hn = norm(str(h)).strip()
                if "tip_i" not in col_map and hn in ("тип", "тип тк"):
                    col_map["tip_i"] = i
                elif "per_i" not in col_map and hn == "период":
                    col_map["per_i"] = i
                elif "usl_i" not in col_map and hn.startswith("услуг"):
                    col_map["usl_i"] = i
            if "usl_i" in col_map and "tip_i" not in col_map:      # таблица ОКЕЙ: город | услуга | тарифы
                return cells[col_map["usl_i"]].strip() if col_map["usl_i"] < len(cells) else ""
            return self._row_fields(cells, col_map)[2].strip()
        except Exception:
            return ""

    def _row_fields(self, cells, col_map):
        # (тип ТК, период, услуга) строки тарифа — по шапке или по позициям.
        def _c(idx):
            return cells[idx].strip() if idx < len(cells) else ""
        if "tip_i" in col_map:
            tip_row = normalize_tk(_c(col_map["tip_i"]))
            per_raw = _c(col_map["per_i"]) if "per_i" in col_map else ""
            usluga = _c(col_map["usl_i"]) if "usl_i" in col_map else ""
        else:
            per_l0 = norm(cells[2]) if len(cells) > 2 else ""
            has_p0 = per_l0 in ("день", "ночь")
            per_raw = cells[2].strip() if has_p0 else ""
            ui = 3 if has_p0 else 2
            usluga = cells[ui].strip() if len(cells) > ui else ""
            tip_row = normalize_tk(cells[1]) if len(cells) > 1 else ""
        return tip_row.strip(), per_raw, usluga

    def _offline_row_rate(self, r, lvl):
        # Ставка нужного уровня из строки тарифа (обе таблицы: "1,2,3" и "1 ур, 2 ур").
        cells = r["cells"]
        hdr = r.get("header", [])
        new_style = sum(1 for h in hdr[4:8] if numcell(h)) >= 2
        base, step = (4, 1) if new_style else (3, 2)
        if lvl >= 1:
            for i, h in enumerate(hdr):
                hn = norm(str(h)).replace(" ", "").replace(".", "")
                if hn == str(lvl) or re.search(rf"(?:^|\D){lvl}ур", hn):
                    if i < len(cells) and cells[i].strip():
                        return cells[i].strip()
            idx2 = base + (lvl - 1) * step
            if idx2 < len(cells) and cells[idx2].strip():
                return cells[idx2].strip()
            return ""
        idx2 = base
        if idx2 < len(cells) and cells[idx2].strip():
            return numcell(cells[idx2]) or cells[idx2].strip()
        return ""

    def _orig_picker_rate(self, city_vars, tip_n, lvl, want_night):
        """Лента пикеры ГМ / СМ (оригинал): штучка (пик) и почасовая по уровню ЧТС.

        Шапка в 2 строки: названия групп (ЧТС СТО без НДС / За час, пикер, ночь ...)
        и номера уровней 1..5 под ними. Возвращает (почасовая, пик, строка, лист_есть).
        """
        gids = [1941662262] if tip_n == "СМ" else [801978725]
        if not tip_n:
            gids = [801978725, 1941662262]
        sheet_found = False
        for gid in gids:
            rows = [r for r in self.records if (r["book"], r["gid"]) == ("Тарифы", gid)]
            if not rows:
                continue
            sheet_found = True
            titles, levels = {}, []
            for h in rows:
                if h["row"] > 3:
                    break
                lv = [(i, self._header_level(c)) for i, c in enumerate(h["cells"])
                      if self._header_level(c)]
                if len(lv) >= 3 and [x[1] for x in lv[:3]] == [1, 2, 3]:
                    levels.extend(lv)
                else:
                    for i, c in enumerate(h["cells"]):
                        cn = norm(c).strip()
                        if cn and not re.fullmatch(r"[\d\s.,]+", cn):
                            titles[i] = cn
            peak_col = next((i for i, t in titles.items() if "штучка" in t), None)
            group_cols = sorted(i for i, t in titles.items()
                                if i >= 1 and "штучка" not in t and t != "город")

            def group_of(col):
                g = [gc for gc in group_cols if gc <= col]
                return g[-1] if g else None

            def find_group(pred):
                return next((gc for gc in group_cols if pred(titles[gc])), None)
            day_g = find_group(lambda t: "чтс" in t)
            night_g = find_group(lambda t: "пикер" in t and "ночь" in t)
            gsel = night_g if want_night else day_g
            lvl_col = next((i for i, l in levels if l == lvl and group_of(i) == gsel), None)
            log(f"Пикеры (оригинал) gid={gid}: группы={ {titles[g]: g for g in group_cols} } "
                f"peak_col={peak_col} уровень {lvl} -> колонка {lvl_col}")
            for r in rows:
                cells = r["cells"]
                c0 = norm(cells[0]).strip() if cells else ""
                if not c0 or not self._city_ok(city_vars, c0):
                    continue
                hv = cells[lvl_col].strip() if lvl_col is not None and lvl_col < len(cells) else ""
                pv = cells[peak_col].strip() if peak_col is not None and peak_col < len(cells) else ""
                return clean_rate(hv), clean_rate(pv), r, True
        return "", "", None, sheet_found

    def on_vac_select(self, _event=None):
        # Пока человек печатает адрес, первая строка выделяется сама на каждой паузе —
        # тяжёлый расчёт ставки откладываем, пока ввод не затихнет.
        aid = getattr(self, "_sel_after", None)
        if aid:
            try:
                self.root.after_cancel(aid)
            except Exception:
                pass
            self._sel_after = None
        if time.monotonic() - getattr(self, "_last_key", 0.0) < 1.0:
            self._sel_after = self.root.after(500, self._on_vac_select_now)
            return
        self._on_vac_select_now()

    def _on_vac_select_now(self):
        self._sel_after = None
        t0 = time.perf_counter()
        try:
            self._on_vac_select_impl()
        finally:
            dt = time.perf_counter() - t0
            if dt > 0.3:
                log(f"Расчёт ставки занял {dt * 1000:.0f} мс")

    def _on_vac_select_impl(self):
        sel = self.tree_vac.selection()
        if not sel:
            return
        idx = int(sel[0])
        if idx >= len(self.vacancies):
            return
        self._calc_vac(self.vacancies[idx])

    def _sheet_rows(self, sheets):
        """Строки только нужных листов. Отбираются один раз на загрузку базы: раньше каждый расчёт ставки
        перебирал вообще всю базу (десятки тысяч строк) ради нескольких сотен строк тарифов."""
        c = getattr(self, "_sr_cache", None)
        if c is None or c[0] is not self.records:
            c = (self.records, {})
            self._sr_cache = c
        key = frozenset(sheets)
        lst = c[1].get(key)
        if lst is None:
            lst = [r for r in self.records if (r["book"], r["gid"]) in key]
            c[1][key] = lst
        return lst

    def _rate_records(self, mode):
        # строки тарифов режима — отбираются один раз на загрузку, а не при каждом выборе вакансии
        c = getattr(self, "_rr_cache", None)
        if c is None or c[0] is not self.records:
            c = (self.records, {})
            self._rr_cache = c
        lst = c[1].get(mode)
        if lst is None:
            rs = set(MODES[mode]["rates"])
            lst = [r for r in self.records if (r["book"], r["gid"]) in rs]
            c[1][mode] = lst
        return lst

    def _rate_for_level(self, rec, level):
        """Ставка этой же вакансии, как будто ЧТС = level (для уровней из комментария).
        Возвращает (ставка, пометка). В таблице «Цены оффлайн» уровней только до 5: для 6–15
        берём таблицу ЯС (там 1–15) и помечаем это."""
        saved = (self.current_vac, self._key, self.rates, getattr(self, "_audit", False),
                 getattr(self, "_audit_note", ""))
        self._audit = True
        try:
            self._force_kind = ""
            self._calc_vac(rec, force_lvl=level)
            val = (self._key.get("ставка") or "").strip()
            if not val and level > 5:
                self._force_kind = "таблица1"
                self._calc_vac(rec, force_lvl=level)
                val = (self._key.get("ставка") or "").strip()
                if val:
                    return val, "табл. ЯС"
            return val, ""
        except Exception:
            log("ОШИБКА расчёта по уровню из комментария", exc=True)
            return "", ""
        finally:
            self._force_kind = ""
            self.current_vac, self._key, self.rates, self._audit, self._audit_note = saved

    def _calc_vac(self, rec, force_lvl=None, mode=None):
        # audit=True — «Проверка ставок»: считаем так же, но интерфейс не трогаем
        audit = getattr(self, "_audit", False)
        self.current_vac = rec
        self._key = extract_vacancy(rec)
        if not audit:
            ts_ = self._new_ts(rec)
            self._key["новое"] = (f"добавлена {datetime.datetime.fromtimestamp(ts_):%d.%m в %H:%M}"
                                  if ts_ else "")
            self._key["выплаты"] = self._payout_value()
        if force_lvl:
            # считаем так, будто в ЧТС стоит другой уровень; формат записи («3» или «3 ур») сохраняем
            old = self._key.get("чтс", "") or ""
            self._key["чтс_num"] = force_lvl
            self._key["чтс"] = (re.sub(r"\d+", str(force_lvl), old, count=1)
                                if re.search(r"[1-9]", old) else (f"{force_lvl} ур" if force_lvl <= 5 else str(force_lvl)))
        if not audit and self._mode() in ("Оффлайн", "Онлайн", "Дом Лента"):
            self._geo_enqueue([self._geo_item(self._key)], front=True)
            self._key["район"] = self._district_label(self._key)

        city = norm(self._key.get("город", ""))
        city_vars = [city] + [norm(a) for a in CITY_ALIASES.get(city, [])]
        # «Ленинградская область» — не город: ищем настоящий населённый пункт по адресу (Кингисепп…)
        extra_v, shown_loc = self._extra_city_variants(city, self._key.get("адрес", ""))
        city_vars += [x for x in extra_v if x not in city_vars]
        self._key["нп"] = shown_loc
        r_loc = _DISTRICTS.get(_geo_key(city, norm(self._key.get("адрес", ""))))
        self._key["_loc_used"] = norm(r_loc.get("loc", "")) if isinstance(r_loc, dict) else ""
        job = fix_typos(norm(self._key.get("должность", "")))
        tip_n = self._key.get("тип_тк_n", "")  # ГМ / СМ
        if tip_n in ("ТШ", "ЗОО"):
            # табакошоп / зоомаркет: в тарифах такие строки записаны с типом ТК «ГМ»
            if not audit:
                log(f"Тип ТК «{tip_n}» -> ставки по типу ГМ")
            tip_n = "ГМ"
        lvl = self._key.get("чтс_num", 0)
        mode = mode or self._mode()
        want_kind = self._chts_kind(self._key.get("чтс", ""), lvl)
        # ЧТС в вакансии не указан: Оффлайн — «Цены оффлайн (оригинал)», Онлайн — «Лента
        # пикеры ГМ/СМ (оригинал)»; в обоих случаях считаем как 1 ЧТС
        no_chts = lvl < 1 and mode in ("Оффлайн", "Онлайн")
        if no_chts:
            lvl, want_kind = 1, "цены оффлайн"

        # выбранный фильтр услуги (Оффлайн)
        svc_sel = "" if getattr(self, "_audit_all", False) else norm(self.f_service.get()).strip()
        if svc_sel in ("(все услуги)", ""):
            svc_sel = ""


        # спец.фильтр: True — только спец-тарифы, False — без спец-тарифов
        use_special = self.use_special.get()

        # включённые услуги проектов (настройки внизу окна)
        enabled_services = [norm(s) for s, v in self.svc_vars.items() if v.get()]

        if not city:
            if audit:
                self._key["ставка"] = ""
                self._audit_note = "в вакансии не указан город"
                return
            self.tree_rate.delete(*self.tree_rate.get_children())
            self.rates = []
            self._refresh_key_labels()
            self._finish_rates("Ставки не найдены — в вакансии не указан город")
            return

        rate_sheets = set(MODES[mode]["rates"])
        okey = mode == "Оффлайн" and bool(self._key.get("окей"))
        # Продавец-универсал: почасовая по услуге «планограммы и ценники» + ставка РТЗ
        usl_raw_n = fix_typos(norm(self._key.get("услуга", "")))
        # «Универсальная услуга для ММФ» — самостоятельная услуга со своей строкой в тарифах
        # (не РТЗ+кассир), поэтому считается как обычная услуга по точному названию
        own_mmf = "ммф" in usl_raw_n or (
            mode == "Оффлайн" and self._has_exact_service(city_vars, self._key.get("услуга", ""),
                                                          rate_sheets))
        is_univ = mode == "Оффлайн" and not own_mmf and (
            "универсальн" in usl_raw_n or ("универсал" in job and "продавец" in job))
        eff_usl = UNIVERSAL_TARIFF_SERVICE if is_univ else self._key.get("услуга", "")
        if mode == "Оффлайн" and not is_univ:
            canon = match_offline_service(eff_usl)
            if canon:
                eff_usl = canon

        # Вингараж с услугой «для ММФ»: в тарифах такая услуга записана с типом ТК «СМ»
        if tip_n == "ВГ" and "ммф" in norm(eff_usl):
            tip_n = "СМ"

        # Оффлайн: таблицу ставки может задавать услуга (настройки) — приоритетнее ЧТС
        # (должно стоять ПОСЛЕ расчёта eff_usl, иначе UnboundLocalError и ставка пропадает)
        tbl_src = "ЧТС не указан → считаем как 1" if no_chts else "по ЧТС"
        if mode == "Оффлайн":
            fk = self._service_table_kind(eff_usl, job, svc_sel)
            if fk:
                want_kind, tbl_src = fk, "по настройке услуги"
        if mode == "Оффлайн" and want_kind and tbl_src != "по настройке услуги" and eff_usl:
            if not self._kind_has_service(want_kind, city_vars, eff_usl, rate_sheets):
                alt_kind = "цены оффлайн" if want_kind == "таблица1" else "таблица1"
                if self._kind_has_service(alt_kind, city_vars, eff_usl, rate_sheets):
                    log(f"Ставка: услуги {eff_usl!r} нет в таблице {want_kind!r} для города — "
                        f"беру {alt_kind!r}")
                    want_kind, tbl_src = alt_kind, "услуги нет в таблице по ЧТС → другая таблица"
        rtz_val, rtz_row = "", None
        inc = None          # структура ставки для расчёта дохода
        used_rows = []
        self.rates = []
        calc_parts = []  # авто-расчёт ставки
        used_services = set()  # по каждой услуге — только одна строка расчёта
        off_vac, off_job, off_per_fb = [], [], []  # совпало по услуге / по должности / другой период
        city_seen = False   # город вообще есть в таблицах тарифов
        spec_ids = set()    # id строк тарифа, помеченных как «спец»
        hourly_cands = []   # Онлайн: кандидаты почасовой (строка, ставка, спец?, период ок?)
        spec_note = ""

        # какой период нужен: по должности ("Пикер (Ночь)") или графику ("2/2 в ночь").
        # "день/ночь" в графике — это смешанный график, считаем по дню.
        graph_n = norm(self._key.get("график", ""))
        want_night = ("ночь" in job
                      or ("ночь" in graph_n and "день" not in graph_n))
        hourly_val, peak_val = "", ""
        hourly_note, peak_note = "", ""
        peak_matched = False
        peak_fallback = []    # пик-строки без города (общие)
        city_first = {}       # последнее непустое значение col0 по листу (склеенные ячейки)
        # Разнорабочий (Онлайн) = ставка как у пикера, но только почасовая, без пика
        no_peak = "разнорабоч" in job and not ("пикер" in job or "комплект" in job)
        is_picker = "пикер" in job or "комплект" in job or no_peak
        use_orig = (mode == "Онлайн" and is_picker and want_kind == "цены оффлайн")
        rate_note = ""      # пояснение — в строку статуса, НЕ в ставку
        # курьеры (Онлайн): авто — «Авто курьеры ЯС СМЗ», вело/электровело — «Вело лента»
        courier_kind = ""
        if mode == "Онлайн" and not is_picker:
            if "авто" in job or "кгт" in job:
                courier_kind = "авто"
            elif "вело" in job:
                courier_kind = "вело"
        courier_hits = []   # (строка листа, блок таблицы)

        for r in self._rate_records(mode):
            if mode == "Дом Лента":
                continue   # Дом Лента считается отдельно (_dom_lookup)

            sheet_name = r["sheet"]
            sheet_l = norm(sheet_name)
            kind = rate_kind(r)
            cells = r["cells"]
            # таблица ОКЕЙ — только для вакансий юр. лица ОКЕЙ, и тогда ТОЛЬКО она
            if (kind == "окей") != okey and (kind == "окей" or okey):
                continue

            # Онлайн: таблица должна быть разрешена для должности
            if mode == "Онлайн":
                allowed = self._allowed_rate_sheets(job)
                if not allowed or not (kind in allowed or any(a in sheet_l for a in allowed)):
                    continue

            # Онлайн-курьеры: город и формат проверяем по каждому блоку таблицы отдельно
            if mode == "Онлайн" and courier_kind:
                if kind != courier_kind:
                    continue
                for b in self._courier_blocks(r):
                    if not self._city_ok(city_vars, b["city_n"]):
                        continue
                    city_seen = True
                    if courier_kind == "авто" and tip_n and b["fmt"] and b["fmt"] != tip_n:
                        continue
                    courier_hits.append((r, b))
                continue

            # Онлайн-пикеры: ЧТС "N ур" -> листы "Лента пикеры ГМ/СМ (оригинал)"
            # (считаются отдельно ниже), ЧТС "N" -> Таблица1 + Тариф за пик ЯС
            if mode == "Онлайн" and is_picker and (
                    kind == "пикеры оригинал"
                    or (use_orig and kind in ("таблица1", "тариф за пик"))):
                continue

            # колонки по шапке (Город / Тип / Период / Услуга) — устойчиво
            # к пустым колонкам и сдвигам структуры таблицы
            col_map = {}
            hdr_row = r.get("header") or []
            for i, h in enumerate(hdr_row):
                hn = norm(str(h)).strip()
                if "city_i" not in col_map and hn == "город":
                    col_map["city_i"] = i
                elif "tip_i" not in col_map and hn in ("тип", "тип тк"):
                    col_map["tip_i"] = i
                elif "per_i" not in col_map and hn == "период":
                    col_map["per_i"] = i
                elif "usl_i" not in col_map and hn.startswith("услуг"):
                    col_map["usl_i"] = i

            def _cell(idx):
                return cells[idx].strip() if idx < len(cells) else ""

            if "city_i" in col_map:
                first_n = norm(_cell(col_map["city_i"]))
            else:
                first_n = norm(cells[0].strip()) if cells else ""
            if first_n:
                city_first[sheet_name] = first_n   # склеенные ячейки: берём последний город сверху
            eff_first = first_n or city_first.get(sheet_name, "")

            # пик-лист (Тариф за пик ЯС): только для пикеров
            if mode == "Онлайн" and kind == "тариф за пик":
                if not is_picker or no_peak:
                    continue
                tip_row = normalize_tk(cells[1]) if len(cells) > 1 else ""
                if tip_row and tip_row not in ("ГМ", "СМ"):
                    continue
                if tip_n and tip_row and tip_row != tip_n:
                    continue
                pv = self._peak_row_value(r, lvl)
                univ = ((not eff_first) or normalize_tk(eff_first) in ("ГМ", "СМ")
                        or eff_first in ("тк", "тип"))
                if self._city_ok(city_vars, eff_first):
                    city_seen = True
                    if pv and not peak_val:
                        peak_matched = True
                        peak_val = pv
                        self.rates.append(r)
                elif univ and pv:
                    peak_fallback.append((r, pv))
                continue

            if not self._city_ok(city_vars, eff_first):
                continue
            city_seen = True

            # ========== ОФФЛАЙН ==========
            if mode == "Оффлайн":
                if kind in ("цены оффлайн", "таблица1"):
                    # нужная таблица — по записи ЧТС ("1,2,3" или "1 ур, 2 ур")
                    if want_kind and kind != want_kind:
                        continue
                    tip_row, per_raw, usluga = self._row_fields(cells, col_map)
                    if tip_n and tip_row and tip_row != tip_n:
                        continue
                    per_l = norm(per_raw)
                    has_period = per_l in ("день", "ночь")
                    usl_n = norm(usluga)
                    if not usl_n:
                        continue
                    if SPEC_RE.search(r["search"]):
                        spec_ids.add(id(r))
                    if has_period and (per_l == "ночь") != want_night:
                        off_per_fb.append((r, usluga, tip_row, kind))
                        continue
                    vac_usl = norm(eff_usl)
                    if vac_usl and svc_score(vac_usl, usluga):
                        # ставка строго по услуге из колонки "Услуга" вакансии
                        # (для ЛЮБОЙ должности, фильтры услуг тут не мешают)
                        off_vac.append((r, usluga, tip_row, kind))
                    elif not vac_usl:
                        ok = False
                        if svc_sel:
                            ok = svc_sel in usl_n
                        else:
                            for job_keys, svc_keys in OFFLINE_JOB_TO_SERVICE:
                                if any(jk in job for jk in job_keys):
                                    ok = any(sk in usl_n for sk in svc_keys)
                                    break
                            else:
                                ok = True
                        if ok:
                            off_vac.append((r, usluga, tip_row, kind))
                    else:
                        # услуга вакансии есть, но не совпала — запас по должности
                        for job_keys, svc_keys in OFFLINE_JOB_TO_SERVICE:
                            if any(jk in job for jk in job_keys):
                                if any(sk in usl_n for sk in svc_keys):
                                    off_job.append((r, usluga, tip_row, kind))
                                break
                elif kind == "ртз":
                    tip_row = normalize_tk(cells[1]) if len(cells) > 1 else ""
                    if tip_n and tip_row and tip_row != tip_n:
                        continue
                    # РТЗ нужна только универсалу (РТЗ + кассир) — её добавляет блок ниже
                    # (is_univ); у остальных вакансий строка РТЗ в списке ставок только путает
                    if is_univ:
                        self.rates.append(r)
                continue

            # ========== ОНЛАЙН ==========
            if mode == "Онлайн":
                if is_picker:
                    # Почасовая — как в Оффлайне: по записи ЧТС одна из двух таблиц
                    if kind in ("таблица1", "цены оффлайн"):
                        if want_kind and kind != want_kind:
                            continue
                        tip_row, per_raw, usluga = self._row_fields(cells, col_map)
                        if tip_n and tip_row and tip_row != tip_n:
                            continue
                        joined = norm(" | ".join(cells[:8]))
                        # услуга может называться по-разному ("комплектация"/"комплектации заказов")
                        if "комплектаци" not in joined:
                            continue
                        if "маркетплейс" in joined or "даркстор" in joined:
                            continue
                        spec_row = SPEC_RE.search(r["search"]) is not None
                        per_l = norm(per_raw)
                        rate_val = self._offline_row_rate(r, lvl)
                        period_ok = not (per_l in ("день", "ночь")
                                         and (per_l == "ночь") != want_night)
                        hourly_cands.append((r, rate_val, spec_row, period_ok))
                elif "авто" in job or "кгт" in job:
                    if kind != "авто":
                        continue
                    self.rates.append(r)
                elif "вело" in job:
                    if kind != "вело":
                        continue
                    self.rates.append(r)
                continue

            self.rates.append(r)

        if use_orig:
            oh, op, orow, sheet_ok = self._orig_picker_rate(city_vars, tip_n, lvl, want_night)
            hourly_val, peak_val = oh, ("" if no_peak else op)
            if orow is not None:
                city_seen = True
                self.rates.insert(0, orow)
            elif sheet_ok:
                rate_note = f"города «{self._key.get('город', '')}» нет в листе «Лента пикеры {tip_n or 'ГМ'} (оригинал)»"
            else:
                rate_note = "лист «Лента пикеры (оригинал)» не загружен"
            if orow is not None and not oh:
                rate_note = "почасовая для этого уровня в таблице не найдена"

        # ---------- ДОМ ЛЕНТА: ставка по услуге вакансии ----------
        dom_val, dom_note = "", ""
        if mode == "Дом Лента":
            usl_v = self._key.get("услуга", "")
            vid_v = self._key.get("вид_услуги", "")
            matched, dom_val, dom_city, via_region = self._dom_lookup(
                city, usl_v, vid_v, lvl, rate_sheets, self._key.get("адрес", ""))
            seen = {id(x) for x in matched}
            others = ([x for x in self.records
                       if (x["book"], x["gid"]) in rate_sheets
                       and city_in_text(dom_city, x["search"]) and id(x) not in seen]
                      if dom_city else [])
            self.rates = matched + others
            city_seen = bool(dom_city)
            if dom_city and via_region:
                dom_note = (f"города «{self._key.get('город', '')}» нет в тарифах — "
                            f"взята ставка г. {dom_city.title()} (по области)")
            log(f"Дом Лента ставка: город={city!r} услуга={usl_v!r} вид={vid_v!r} "
                f"ур.{lvl} -> совпало строк {len(matched)}, значение {dom_val!r}")
            if not matched:
                sample = [x["text"][:120] for x in self.records
                          if (x["book"], x["gid"]) in rate_sheets][:6]
                log(f"Дом Лента тарифы: строки не найдены. Первые строки листа: {sample}")

        # ---------- РТЗ для универсала: первое число в строке города (напр. 0,28) ----------
        if is_univ:
            rtz_row, rtz_val = self._rtz_lookup(city_vars, tip_n, rate_sheets)
            if rtz_row is not None and not any(x is rtz_row for x in self.rates):
                self.rates.append(rtz_row)
            log(f"Универсал: город={city!r} тип={tip_n!r} РТЗ={rtz_val!r}")

        # ---------- ОКЕЙ: ставка из таблицы ОКЕЙ (город + услуга + уровень) ----------
        okey_note = ""
        if okey:
            vac_usl_k = eff_usl
            lvl_k = lvl if lvl >= 1 else 1        # ЧТС пусто -> 1 уровень
            found, fill_c = [], ""
            for r in self._sheet_rows(rate_sheets):
                if (r["book"], r["gid"]) not in rate_sheets or rate_kind(r) != "окей":
                    continue
                if r["row"] == 1:
                    continue
                cl = r["cells"]
                c0 = cl[0].strip() if cl else ""
                if c0:
                    fill_c = norm(c0)
                if not self._city_ok(city_vars, fill_c):
                    continue
                city_seen = True
                found.append(r)
            lvl_col = None
            for r in found[:1] or [None]:
                hdr_k = (r or {}).get("header") or []
                for i, h in enumerate(hdr_k):
                    m = re.search(r"тариф\s*(\d+)\s*уров", norm(str(h)))
                    if m and int(m.group(1)) == lvl_k:
                        lvl_col = i
                        break
                if lvl_col is None and 1 <= lvl_k <= 5:
                    lvl_col = 1 + lvl_k       # C..G = тариф 1–5 уровня
            chosen_k = []
            if vac_usl_k.strip():
                best = max((svc_score(vac_usl_k, r["cells"][1]) for r in found\
                            if len(r["cells"]) > 1), default=0)
                if best:
                    chosen_k = [r for r in found if len(r["cells"]) > 1
                                and svc_score(vac_usl_k, r["cells"][1]) == best]
            if not chosen_k:
                svc_keys_k = None
                for job_keys, svc_keys in OFFLINE_JOB_TO_SERVICE:
                    if any(jk in job for jk in job_keys):
                        svc_keys_k = svc_keys
                        break
                for r in found:
                    u = norm(r["cells"][1]) if len(r["cells"]) > 1 else ""
                    if svc_sel and svc_sel not in u:
                        continue
                    if svc_keys_k is None or any(k_ in u for k_ in svc_keys_k):
                        chosen_k.append(r)
                if chosen_k and vac_usl_k.strip():
                    okey_note = "услуги вакансии нет в таблице ОКЕЙ — подобрано по должности"
            shown_k, seen_u = [], set()
            for r in chosen_k:
                u = norm(r["cells"][1])
                if u in seen_u:
                    continue
                seen_u.add(u)
                v = (r["cells"][lvl_col].strip()
                     if lvl_col is not None and lvl_col < len(r["cells"]) else "")
                parts_k = []
                for ci in range(2, min(len(r["cells"]), 7)):
                    mark = " ◄" if ci == lvl_col else ""
                    parts_k.append(f"{ci - 1}:{r['cells'][ci].strip()}{mark}")
                info_k = f"{r['cells'][0].strip() or fill_c} | {r['cells'][1].strip()} | " + "  ".join(parts_k)
                shown_k.append(dict(r, text=info_k, search=norm(info_k)))
                if v:
                    calc_parts.append(v)
            self.rates = (shown_k or found[:6]) + ([rtz_row] if rtz_row is not None else [])
            if chosen_k and not calc_parts:
                okey_note = f"в таблице ОКЕЙ нет тарифа {lvl_k} уровня"
            log(f"ОКЕЙ ставка: город={city!r} услуга={vac_usl_k!r} ур.{lvl_k} -> "
                f"строк {len(chosen_k)}, значения {calc_parts}")

        # ---------- ОФФЛАЙН: расчёт ставки по выбранным строкам ----------
        if mode == "Оффлайн" and not okey:
            # спец-ставка: при включённой галочке берём спец-строки, а если их нет —
            # обычные (с пометкой). При выключенной — только обычные.
            def _spec_pick(lst):
                sp = [it for it in lst if id(it[0]) in spec_ids]
                nm = [it for it in lst if id(it[0]) not in spec_ids]
                return (sp or nm) if use_special else nm
            off_vac, off_job, off_per_fb = (_spec_pick(off_vac), _spec_pick(off_job),
                                            _spec_pick(off_per_fb))
            vac_usl_o = eff_usl
            own_usl = False   # ставка найдена по услуге самой вакансии
            if off_vac:
                best_sc = max(svc_score(vac_usl_o, it[1]) for it in off_vac) if vac_usl_o.strip() else 0
                chosen = ([it for it in off_vac if svc_score(vac_usl_o, it[1]) == best_sc]
                          if vac_usl_o.strip() else off_vac)
                own_usl = bool(vac_usl_o.strip())
            else:
                fb_same = ([it for it in off_per_fb if svc_score(vac_usl_o, it[1])]
                           if vac_usl_o.strip() else [])
                if fb_same:
                    best_sc = max(svc_score(vac_usl_o, it[1]) for it in fb_same)
                    chosen = [it for it in fb_same if svc_score(vac_usl_o, it[1]) == best_sc]
                    own_usl = True
                elif vac_usl_o.strip():
                    # у вакансии своя услуга, а в тарифах города её нет: НЕ подставляем
                    # ставки других услуг (раньше брались «по должности» — давало неточности)
                    chosen = []
                    okey_note = f"услуга «{vac_usl_o}» не найдена в таблице тарифов города"
                else:
                    chosen = off_job or off_per_fb
            if chosen:
                pref = [it for it in chosen if it[3] == "цены оффлайн"]
                if pref:
                    chosen = pref
            # галочки проектов и выпадающий фильтр услуги — только когда
            # у вакансии своей услуги нет (иначе считаем по её услуге)
            if not own_usl:
                if enabled_services:
                    filt = [it for it in chosen
                            if any(s in norm(it[1]) for s in enabled_services)]
                    if filt:
                        chosen = filt
                if svc_sel:
                    filt2 = [it for it in chosen if svc_sel in norm(it[1])]
                    if filt2:
                        chosen = filt2

            if use_special and chosen and not any(id(it[0]) in spec_ids for it in chosen):
                spec_note = " (спец-ставки в таблице нет — обычная)"
            used_rows = []
            for r, usluga, tip_row, _kind in chosen:
                usl_n = norm(usluga)
                if usl_n in used_services:
                    continue
                rate_val = self._offline_row_rate(r, lvl)
                if rate_val:
                    # в авто-ставке — только цифра, без пояснений
                    calc_parts.append(rate_val)
                    used_services.add(usl_n)
                    used_rows.append(r)
                    if own_usl:
                        break   # по услуге вакансии — ровно одна почасовая ставка
            self.rates.extend(used_rows or [it[0] for it in chosen])

        # курьеры (Онлайн): итоговый текст ставки и строки для списка
        courier_text = ""
        if courier_kind and courier_hits:
            multi = len({b["fmt"] for _r, b in courier_hits}) > 1
            texts, seen_c = [], set()
            for r, b in courier_hits:
                t = self._courier_text(courier_kind, b)
                if not t or (b["city_n"], b["fmt"], t) in seen_c:
                    continue
                seen_c.add((b["city_n"], b["fmt"], t))
                texts.append((f"{b['fmt']}: " if multi and b["fmt"] else "") + t)
                info = " | ".join(x for x in (b["city"], b["fmt"], b["div"], t) if x)
                self.rates.append(dict(r, text=info, search=norm(info)))
            courier_text = "  ||  ".join(texts)

        # пик: если по городу не нашлось — берём общие строки листа (без города)
        if not peak_matched and peak_fallback:
            for r, v in peak_fallback:
                if v and not peak_val:
                    peak_val = v
                    peak_note = " (пик: общая строка без города)"
                    self.rates.append(r)

        # Онлайн, почасовая: одна строка. Спец-ставка предпочтительна (если галочка
        # включена), но при её отсутствии берём обычную; нужный период (день/ночь) —
        # приоритетнее, но при его отсутствии берём другой с пометкой.
        if mode == "Онлайн" and is_picker:
            cands = [c for c in hourly_cands if c[1]]
            if not use_special:
                cands = [c for c in cands if not c[2]]
            # приоритет: нужный период важнее, затем спец-строка (если галочка включена)
            pick = min(cands, key=lambda c: (0 if c[3] else 2) + (0 if c[2] else 1),
                       default=None)
            if pick is not None and not pick[3]:
                hourly_note = (" (в таблице нет строки "
                               + ("ночь" if want_night else "день") + ")")
            if pick:
                hourly_val = pick[1]
                self.rates.insert(0, pick[0])
                if use_special and not pick[2]:
                    spec_note = " (спец-ставки в таблице нет — обычная)"

        # ставка в ключевых полях — ТОЛЬКО цифры; пояснения идут в строку статуса
        no_city = f"города «{self._key.get('город', '')}» нет в таблицах тарифов"
        if okey:
            no_city = f"города «{self._key.get('город', '')}» нет в таблице ОКЕЙ"
        if mode == "Онлайн" and is_picker:
            nums = [clean_rate(v) for v in (hourly_val, peak_val)]
            nums = [v for v in nums if v]
            self._key["ставка"] = " + ".join(nums)
            if nums:
                inc = {"kind": "picker", "hourly": clean_rate(hourly_val),
                       "peak": "" if no_peak else clean_rate(peak_val)}
            if not nums:
                rate_note = rate_note or ("ставка не найдена" if city_seen else no_city)
            elif not peak_val and not no_peak:
                rate_note = rate_note or "пик: нет строки в таблице"
            if nums and not clean_rate(hourly_val):
                rate_note = (rate_note + f" ⚠ почасовая ставка не найдена: в таблице почасовых нет "
                                         f"города «{self._key.get('город', '')}» (показан только пик)").strip()
            rate_note = (rate_note + " " + (peak_note + hourly_note + spec_note).strip()).strip()
        elif mode == "Онлайн" and courier_kind:
            self._key["ставка"] = courier_text
            if courier_hits:
                bsel = next((b_ for _r, b_ in courier_hits
                             if not tip_n or not b_["fmt"] or b_["fmt"] == tip_n), courier_hits[0][1])
                inc = {"kind": courier_kind, "b": bsel}
            if not courier_text:
                rate_note = "ставка не найдена" if city_seen else no_city
        elif mode == "Дом Лента":
            self._key["ставка"] = clean_rate(dom_val) if dom_val else ""
            if dom_val and " | " in dom_val:
                self._key["ставка"] = " | ".join(clean_rate(x) for x in dom_val.split(" | "))
            inc = {"kind": "hourly", "vals": [clean_rate(x) for x in (dom_val or "").split(" | ")]}
            if not self._key["ставка"]:
                base = ("ставка не найдена" if city_seen else no_city) \
                    if (self._key.get("услуга") or self._key.get("вид_услуги") or "").strip() \
                    else "в вакансии не указана услуга"
                rate_note = (base + " " + dom_note).strip()
            else:
                rate_note = dom_note
        else:
            parts = [clean_rate(v) for v in calc_parts]
            parts = [v for v in parts if v]
            self._key["ставка"] = "  |  ".join(parts)
            inc = {"kind": "hourly", "vals": parts}
            if is_univ and parts:
                if rtz_val:
                    self._key["ставка"] = f"{parts[0]} + {clean_rate(rtz_val)}"
                    inc = {"kind": "universal", "vals": [parts[0]], "rtz": clean_rate(rtz_val)}
                else:
                    okey_note = (okey_note + " " if okey_note else "") + \
                        "(ставка РТЗ для этого города/типа ТК в таблице не найдена)"
            if not parts:
                rate_note = ((okey_note or "ставка не найдена") if city_seen else no_city)
            else:
                rate_note = (okey_note or spec_note).strip()
        self._key["тип_тк"] = self._key.get("тип_тк") or tip_n or "—"
        if not audit:
            try:
                self._key["доход"] = self._income_text(inc, self._key.get("график", ""))
            except Exception:
                log("ОШИБКА расчёта дохода", exc=True)
                self._key["доход"] = ""
        if force_lvl or audit:
            self._key["ур_комм"] = ""
        else:
            self._key["ур_комм"] = self._comment_level_note(
                lvl, used_rows if (mode == "Оффлайн" and not okey) else [], rec)

        if audit:
            self._audit_note = rate_note
            return
        self._refresh_key_labels()
        self.root.after_idle(lambda: self.key_scroll.canvas.yview_moveto(0))

        # список ставок
        self.tree_rate.delete(*self.tree_rate.get_children())
        # какие строки реально участвовали в расчёте (их подсвечиваем целиком)
        used_ids = {id(r_) for r_ in used_rows} if (mode == "Оффлайн" and used_rows) else None
        has_rate = bool((self._key.get("ставка") or "").strip())
        first_used = None
        for i, rrec in enumerate(self.rates[:250]):
            short = rrec["sheet"]
            src_sheet = short
            cells = rrec["cells"]
            info = rrec["text"]
            if "Оффлайн/Пикеры" in short:
                short = "Почас (1,2,3…)"
                if len(cells) >= 5:
                    tip = cells[1] if len(cells) > 1 else ""
                    period = cells[2] if len(cells) > 2 else ""
                    header = rrec.get("header", [])
                    rates_part = []
                    # уровни из шапки, если она есть (4,5,6... = 1ур,2ур,...)
                    header_levels = {i: self._header_level(header[i])
                                     for i in range(4, min(len(cells), len(header)))
                                     if self._header_level(header[i])}
                    if header_levels:
                        for ci, ln in header_levels.items():
                            mark = " ◄" if lvl and ln == lvl else ""
                            rates_part.append(f"{ln}:{cells[ci]}{mark}")
                        rates_part.sort(key=lambda s: int(s.split(':')[0].strip('◄ ')))
                    else:
                        for li, val in enumerate(cells[4:19], start=1):
                            mark = " ◄" if lvl and li == lvl else ""
                            rates_part.append(f"{li}:{val}{mark}")
                    info = f"{tip} | {period} | " + " ".join(rates_part)
            elif "Цены ОФФЛАЙН" in short:
                short = "Цены офф"
            elif "РТЗ" in short:
                short = "РТЗ"
            elif "пик" in short.lower() and "пикеры" not in short.lower():
                short = "Тариф пик"
                if len(cells) > 2:
                    info = f"{cells[1] if len(cells)>1 else ''} | {cells[2]}"
            elif "Авто" in short:
                short = "Авто"
            elif "Вело" in short:
                short = "Вело"
            svc = ""
            if ("Оффлайн/Пикеры" in src_sheet or "Цены ОФФЛАЙН" in src_sheet
                    or "окей" in norm(src_sheet)):
                svc = self._rate_service_name(rrec)
            # РТЗ-надбавка («263 + 0,28») тоже входит в расчёт; строка «пик» — только справка
            if not svc:
                svc = f"строка {rrec['row']}"
            is_used = has_rate and (used_ids is None or id(rrec) in used_ids
                                    or ("РТЗ" in src_sheet and "+" in (self._key.get("ставка") or "")))
            if is_used and first_used is None:
                first_used = i
            self.tree_rate.insert("", "end", iid=str(i), values=(short, svc, info[:700]))
        self._finish_rates("Ставки не найдены" + (f" — {rate_note}" if rate_note else ""))
        if first_used is not None:
            self.current_rate = self.rates[first_used]     # двойной клик/«Ставка» открывают именно её

        spec_tag = " | спец" if use_special else ""
        self.set_status(
            f"{self._key.get('город','')} {tip_n} ур.{lvl}{spec_tag} -> тарифов: {len(self.rates)}"
            + (" | юр. лицо ОКЕЙ → таблица ОКЕЙ" if okey else "")
            + (f" | таблица: {'Цены оффлайн (оригинал)' if want_kind == 'цены оффлайн' else 'Оффлайн/Пикеры ЯС' if want_kind == 'таблица1' else 'любая'} ({tbl_src})"
               if mode == "Оффлайн" and not okey else "")
            + (f" | {rate_note}" if rate_note else ""))

    # ---------- проверка ставок у всех вакансий ----------
    # ---------- проверка ставок (ручная и автоматическая) ----------
    def _audit_collect(self, mode, only=True, okey_only=False):
        vac_sheets = set(MODES[mode]["vacancies"])
        recs = []
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in vac_sheets:
                continue
            if (rec.get("book") == "Дом Лента"
                    and not (rec["cells"] and rec["cells"][0].strip().isdigit())):
                continue
            if only and not rec_active(rec):
                continue
            kv = extract_vacancy(rec)
            c = norm(kv.get("город", "")).strip()
            if not c or c.startswith("город") or norm(kv.get("тк", "")).strip() == "тк":   # шапка листа
                continue
            if okey_only and not kv.get("окей"):
                continue
            recs.append(rec)
        return recs

    def _audit_one(self, mode, rec, memo):
        # одинаковые сочетания считаются один раз (город+должность+услуга+ЧТС+тип ТК…)
        kv = extract_vacancy(rec)
        gr = norm(kv.get("график", ""))
        sig = (mode, norm(kv.get("город", "")), norm(kv.get("должность", "")),
               norm(kv.get("услуга", "")), norm(kv.get("вид_услуги", "")),
               (kv.get("чтс") or "").strip(), kv.get("тип_тк_n", ""), bool(kv.get("окей")),
               "ночь" in gr and "день" not in gr,
               norm(kv.get("адрес", "")) if (mode == "Дом Лента" or is_region_name(norm(kv.get("город", "")))) else "")
        hit = memo.get(sig)
        if hit is None:
            try:
                self._audit_note = ""
                self._calc_vac(rec, mode=mode)
                k = self._key
                hit = {"city": k.get("город", ""), "job": k.get("должность", ""),
                       "svc": k.get("услуга", ""), "chts": k.get("чтс", ""),
                       "tip": k.get("тип_тк", ""), "rate": (k.get("ставка") or "").strip(),
                       "note": self._audit_note or ""}
            except Exception:
                log("Проверка ставок: ошибка расчёта", exc=True)
                hit = {"city": "", "job": "", "svc": "", "chts": "", "tip": "", "rate": "",
                       "note": "ошибка расчёта (см. журнал)"}
            memo[sig] = hit
        return dict(hit, tk=kv.get("тк", ""), addr=kv.get("адрес", ""))

    def _audit_run(self, jobs, on_done, progress=False, slice_s=0.05, pause_ms=20):
        """jobs: [(вкладка, [строки])]. Считает порциями по ~50 мс; состояние окна после
        каждой порции возвращается как было, так что копирование и выбор вакансии не страдают."""
        self._audit_gen += 1
        gen = self._audit_gen
        queue = [(m, rec) for m, recs in jobs for rec in recs]
        results = {m: [] for m, _ in jobs}
        memo, pos, total = {}, [0], len(queue)

        def step():
            if gen != self._audit_gen:
                return                       # запущена другая проверка
            t0 = time.monotonic()
            saved = (self.current_vac, self._key, self.rates, getattr(self, "_audit_note", ""))
            self._audit = self._audit_all = True
            try:
                while pos[0] < total and time.monotonic() - t0 < slice_s:
                    m, rec = queue[pos[0]]
                    pos[0] += 1
                    results[m].append(self._audit_one(m, rec, memo))
            finally:
                self._audit = self._audit_all = False
                self.current_vac, self._key, self.rates, self._audit_note = saved
            if pos[0] < total:
                if progress:
                    self.set_status(f"Проверка ставок: {pos[0]} из {total}…")
                self.root.after(pause_ms, step)
                return
            on_done(results)
        step()

    def audit_rates(self):
        """Ручная проверка: все вакансии текущей вкладки -> отчёт в окне и CSV."""
        mode = self._mode()
        if mode == "Купер":
            messagebox.showinfo("Проверка ставок", "Для вкладки «Купер» проверка не нужна — "
                                "там нет расчёта ставки.", parent=self.root)
            return
        if not self.records:
            messagebox.showinfo("Проверка ставок", "База ещё не загружена — подождите несколько секунд.",
                                parent=self.root)
            return
        if self._audit_manual:
            return
        recs = self._audit_collect(mode, only=self.only_active.get(), okey_only=self._okey_tab())
        self._audit_manual = True
        log(f"Проверка ставок: вкладка {mode}, вакансий {len(recs)}")

        def done(res):
            self._audit_manual = False
            self._audit_report(res[mode], mode)
        self._audit_run([(mode, recs)], done, progress=True)

    def _auto_audit_start(self, force=False):
        """Тихая проверка всех вкладок: не чаще раза в 30 минут (если не форсировано), не пока
        человек печатает, порциями по ~12 мс с паузой 150 мс — интерфейс не тормозит."""
        if not self.auto_audit.get() or not self.records or self._audit_manual:
            return
        now = time.monotonic()
        if not force and now - getattr(self, "_audit_started", -1e9) < 1800:
            return
        if now - getattr(self, "_last_key", 0.0) < 3.0:
            self.root.after(3000, lambda: self._auto_audit_start(force))
            return
        self._audit_started = now
        self._audit_gen += 1                 # отменяет предыдущий прогон
        gen = self._audit_gen
        modes, jobs = ["Онлайн", "Оффлайн", "Дом Лента"], []
        t0 = now

        def collect():
            if gen != self._audit_gen:
                return
            if modes:                         # сбор строк — по одной вкладке за раз
                m = modes.pop(0)
                jobs.append((m, self._audit_collect(m, only=True)))
                self.root.after(80, collect)
                return

            def done(res):
                try:
                    self._auto_audit_done(res, time.monotonic() - t0)
                except Exception:
                    log("ОШИБКА автопроверки ставок", exc=True)
            self._audit_run(jobs, done, slice_s=0.012, pause_ms=150)
        collect()

    def _auto_audit_done(self, res, dt):
        texts, miss_n, part_n, total, keys = [], 0, 0, 0, set()
        for m, lst in res.items():
            A = self._audit_analyze(lst, m)
            total += len(lst)
            miss_n += A["cnt"](A["miss"])
            part_n += A["cnt"](A["partial"])
            texts.append(A["text"])
            for g in A["miss"]:
                r = g["r"]
                keys.add((m, r["city"], r["job"], r["svc"], r["chts"], r["tip"]))
        prev = self._audit_keys
        new_n = len(keys - prev) if prev is not None else 0
        self._audit_keys = keys
        self._auto_audit = {"miss": miss_n, "partial": part_n, "new": new_n,
                            "total": total, "text": "\n\n".join(texts)}
        log(f"Автопроверка ставок: вакансий {total}, без ставки {miss_n}, неполных {part_n}, "
            f"новых сочетаний без ставки {new_n} ({dt:.1f} с)")
        self._render_banner()

    def _audit_analyze(self, results, mode):
        # одинаковые сочетания (город+должность+услуга+ЧТС+тип ТК) считаются одинаково — группируем
        groups = {}
        for r in results:
            key = (r["city"], r["job"], r["svc"], r["chts"], r["tip"], r["rate"], r["note"])
            g = groups.setdefault(key, {"r": r, "tks": [], "addrs": []})
            g["tks"].append(str(r["tk"]).strip())
            g["addrs"].append((str(r["tk"]).strip(), (r.get("addr") or "").strip()))
        miss, partial, multi, ok = [], [], [], 0
        for g in groups.values():
            r = g["r"]
            n = len(g["tks"])
            if not r["rate"]:
                miss.append(g)
            elif "РТЗ" in r["note"] and "не найден" in r["note"]:
                partial.append(g)
            elif r["rate"].count("|") >= 1 and "+" not in r["rate"] and mode == "Оффлайн":
                multi.append(g)
            else:
                ok += n
        cnt = lambda lst: sum(len(g["tks"]) for g in lst)
        order = lambda g: (g["r"]["city"], g["r"]["job"], g["r"]["svc"])

        def addr_lines(g, limit=12):
            # по каким адресам нет ставки: ТК и полный адрес каждой вакансии (повторы убираем)
            seen, out = set(), []
            for tk, ad in g["addrs"]:
                if (tk, ad) in seen:
                    continue
                seen.add((tk, ad))
                out.append(f"        — {('ТК ' + tk + ' · ') if tk else ''}{ad or 'адрес не указан'}")
            extra = len(out) - limit
            out = out[:limit]
            if extra > 0:
                out.append(f"        … и ещё {extra} (полный список — в файле CSV)")
            return out

        def line(g, show_addr=False):
            r = g["r"]
            tks = ", ".join(t for t in g["tks"][:6] if t) + (" …" if len(g["tks"]) > 6 else "")
            head = f"{r['city']} · {r['job'] or '—'}"
            if r["svc"]:
                head += f" · {r['svc']}"
            head += f" · ЧТС {r['chts'] or '—'} · {r['tip'] or '—'}"
            tail = f"  [ТК {tks}, вакансий: {len(g['tks'])}]"
            note = r["note"]
            if not note and not r["rate"]:
                note = ("в таблицах тарифов нет подходящей строки для этого города, типа ТК, услуги "
                        "и уровня ЧТС")
            why = f"\n      причина: {note}" if note else ""
            val = f"\n      ставка: {r['rate']}" if r["rate"] else ""
            where = ("\n      адреса:\n" + "\n".join(addr_lines(g))) if show_addr else ""
            return "  • " + head + tail + val + why + where

        out = [f"ПРОВЕРКА СТАВОК · вкладка «{mode}» · вакансий проверено: {len(results)}",
               f"со ставкой: {ok}   |   БЕЗ СТАВКИ: {cnt(miss)}   |   неполная (нет РТЗ): {cnt(partial)}"
               f"   |   несколько ставок: {cnt(multi)}", ""]
        for title, lst in (("БЕЗ СТАВКИ", miss), ("НЕПОЛНАЯ СТАВКА: у универсала нет РТЗ", partial),
                           ("НЕСКОЛЬКО СТАВОК (проверьте, какая нужна)", multi)):
            out.append(f"=== {title}: {cnt(lst)} вакансий, {len(lst)} сочетаний ===")
            if not lst:
                out.append("  — нет —")
            for g in sorted(lst, key=order)[:400]:
                out.append(line(g, show_addr=(title != "НЕСКОЛЬКО СТАВОК (проверьте, какая нужна)")))
            out.append("")
        text_report = "\n".join(out)
        return {"text": text_report, "ok": ok, "miss": miss, "partial": partial,
                "multi": multi, "cnt": cnt, "order": order}

    def _audit_report(self, results, mode):
        import csv
        A = self._audit_analyze(results, mode)
        text_report, ok, miss, partial, multi = A["text"], A["ok"], A["miss"], A["partial"], A["multi"]
        cnt, order = A["cnt"], A["order"]
        path = os.path.join(BASE, "proverka_stavok.csv")
        try:
            with open(path, "w", encoding="utf-8-sig", newline="") as f:
                wr = csv.writer(f, delimiter=";")
                wr.writerow(["Статус", "Город", "Должность", "Услуга", "ЧТС", "Тип ТК", "Ставка",
                             "Причина", "Вакансий", "ТК", "Адреса"])
                for st, lst in (("нет ставки", miss), ("нет РТЗ", partial), ("несколько ставок", multi)):
                    for g in sorted(lst, key=order):
                        r = g["r"]
                        wr.writerow([st, r["city"], r["job"], r["svc"], r["chts"], r["tip"], r["rate"],
                                     r["note"], len(g["tks"]), ", ".join(t for t in g["tks"] if t),
                                     " | ".join(dict.fromkeys(f"{tk}: {ad}" if tk else ad
                                                              for tk, ad in g["addrs"]))])
        except Exception:
            log("Проверка ставок: не удалось сохранить CSV", exc=True)
            path = ""
        log(f"Проверка ставок: со ставкой {ok}, без ставки {cnt(miss)}, без РТЗ {cnt(partial)}, "
            f"несколько ставок {cnt(multi)}")
        self.set_status(f"Проверка ставок: без ставки {cnt(miss)} из {len(results)}"
                        + (f" · отчёт: {path}" if path else ""))
        self._show_report_window(text_report, path)

    def _show_report_window(self, text_report, path=""):
        w = tk.Toplevel(self.root)
        w.title("Проверка ставок — " + APP_NAME)
        w.geometry("980x640+100+70")
        w.configure(bg=self.t["bg"])
        bar = ttk.Frame(w, padding=(10, 10, 10, 6))
        bar.pack(fill="x")
        txt = tk.Text(w, wrap="word", bg=self.t["field"], fg=self.t["fg"], relief="flat",
                      insertbackground="#ffffff", font=("Consolas", 10), padx=10, pady=8)

        def copy_all():
            w.clipboard_clear()
            w.clipboard_append(text_report)

        ttk.Button(bar, text="Копировать отчёт", style="Accent.TButton", command=copy_all).pack(side="left")
        if path:
            ttk.Button(bar, text="Открыть CSV (Excel)",
                       command=lambda: os.startfile(path)).pack(side="left", padx=8)
            ttk.Label(bar, text=path, style="Muted.TLabel").pack(side="left", padx=8)
        txt.pack(fill="both", expand=True, padx=10, pady=(0, 10))
        txt.insert("1.0", text_report)
        txt.config(state="disabled")

    def on_rate_select(self, _event=None):
        sel = self.tree_rate.selection()
        if not sel or not str(sel[0]).isdigit():
            return           # строка «Ставки не найдены»
        self.current_rate = self.rates[int(sel[0])]

    def _finish_rates(self, empty_text="Ставки не найдены"):
        """Если ставок нет — одна строка с пояснением; высота таблицы = числу строк."""
        if empty_text and not self.tree_rate.get_children():
            self.tree_rate.insert("", "end", iid="none", values=("—", "", empty_text))
        self._fit_rate_pane()

    def _fit_rate_pane(self, force=False):
        # Блок «Ставки» сам растёт и сжимается по числу найденных строк (1, 2, 3…), без
        # вертикальной прокрутки и без возможности менять его размер мышью.
        if self._mode() == "Купер":
            return
        n = max(1, min(len(self.tree_rate.get_children()), 8))
        try:
            self.tree_rate.configure(height=n)
        except tk.TclError:
            pass

    # ---------- копирование ----------
    def _clipboard(self, text):
        if not text or not str(text).strip():
            self.set_status("Пусто")
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(str(text))
        self.root.update_idletasks()
        self.root.update()
        self.set_status("✓ Скопировано")

    def copy(self, field):
        val = self._key.get(field, "")
        if field == "комментарий" and not (val or "").strip():
            val = COMMENT_FALLBACK
        if field == "доп_инфо" and not (val or "").strip() and self._key:
            val = self._info_fallback()
        if field == "выплаты" and (val or "").strip():
            val = "Выплаты: " + val.strip()
        self._clipboard(val)

    def copy_together(self):
        # копирует всё вместе: адрес, ставка, график, комментарий (+ «Выплаты»), без доп. информации
        if self._mode() == "Купер":
            self._cooper_copy()
            return
        k = self._key
        if not k:
            self.set_status("Нет выбранной вакансии")
            return
        parts = []
        if k.get("адрес"):
            parts.append(f"Адрес: {k['адрес']}")
        if k.get("ставка"):
            parts.append(f"Ставка: {k['ставка']}")
        if k.get("ур_комм"):
            parts.append(f"Уровни оплаты в комментарии: {k['ур_комм']}")
        g = (k.get("график") or "").strip()
        parts.append(f"График: {g if g else 'график работы обсуждается на собеседовании'}")
        c = (k.get("комментарий") or "").strip()
        parts.append(f"Комментарий: {c if c else COMMENT_FALLBACK}")
        pl = self._payout_text()          # Оффлайн: «Выплаты: …» последней строкой
        if pl:
            parts.append(pl)
        self._clipboard("\n".join(parts))

    def copy_all(self):
        if self._mode() == "Купер":
            self._cooper_copy()
            return
        k = self._key
        if not k:
            self.set_status("Нет выбранной вакансии")
            return
        parts = []
        if k.get("адрес"):
            parts.append(f"Адрес: {k['адрес']}")
        if k.get("город"):
            parts.append(f"Город: {k['город']}")
        if k.get("тк"):
            parts.append(f"Номер ТК: {k['тк']}")
        if k.get("дивизион"):
            parts.append(f"Дивизион: {k['дивизион']}")
        if k.get("должность"):
            parts.append(f"Должность: {k['должность']}")
        if k.get("тип_тк"):
            parts.append(f"Тип ТК: {k['тип_тк']}")
        if k.get("чтс"):
            parts.append(f"ЧТС: {k['чтс']}")
        if k.get("колво"):
            parts.append(f"Нужно людей: {k['колво']}")
        _ag = (k.get("возраст") or "").strip()
        if _ag and age_bucket(_ag):
            parts.append(f"Возраст: {_ag}")
        if k.get("ставка"):
            parts.append(f"Ставка: {k['ставка']}")
        if k.get("ур_комм"):
            parts.append(f"Уровни оплаты в комментарии: {k['ур_комм']}")
        g = (k.get("график") or "").strip()
        parts.append(f"График: {g if g else 'график работы обсуждается на собеседовании'}")
        if k.get("комментарий"):
            parts.append(f"Доп.информация: {k['комментарий']}")
        if k.get("контакт"):
            parts.append(f"Контакт: {k['контакт']}")
        if k.get("доп"):
            parts.append(f"Период ЧТС: {k['доп']}")
        if not (k.get("доп_инфо") or k.get("контакт") or "").strip():
            parts.append(f"Доп. информация: {self._info_fallback()}")
        pl = self._payout_text()
        if pl:
            parts.append(pl)
        self._clipboard("\n".join(parts))

    def copy_rate(self):
        if self.current_rate:
            self._clipboard(self.current_rate["text"])
        else:
            self.set_status("Выбери тариф в блоке 2")

    # ---------- открыть ----------
    @staticmethod
    def _sheet_row_url(rec):
        """Ссылка на лист Google с выделенной ЦЕЛОЙ строкой (от первой колонки до последней)."""
        n = max(len(rec.get("header") or []), len(rec.get("cells") or []), 1)
        col = ""
        while n:
            n, r = divmod(n - 1, 26)
            col = chr(65 + r) + col
        return (f"https://docs.google.com/spreadsheets/d/{rec['book_id']}"
                f"/edit#gid={rec['gid']}&range=A{rec['row']}:{col}{rec['row']}")

    def _opened_note(self, rec):
        self.set_status(f"Открыт лист «{rec['sheet']}», строка {rec['row']}. Если в таблице другая строка — "
                        f"там включён фильтр и эта строка скрыта: отключите фильтр (Данные → Фильтры)")

    def open_vac(self):
        rec = self.current_vac
        if rec:
            webbrowser.open(self._sheet_row_url(rec))
            self._opened_note(rec)

    def open_rate(self):
        rec = self.current_rate
        sel = self.tree_rate.selection()
        if sel and not str(sel[0]).isdigit():
            return
        if rec:
            self._show_sheet_row(rec)

    def _show_sheet_row(self, rec):
        """Строка тарифа из данных программы: колонка — значение. Не зависит от фильтра в таблице Google
        (если на листе включён фильтр, браузер покажет другую строку)."""
        hdr = list(rec.get("header") or [])
        cells = list(rec.get("cells") or [])
        w = tk.Toplevel(self.root)
        w.title(f"Строка таблицы — {rec.get('sheet', '')}")
        w.configure(bg=self.t["bg"])
        sw, sh = w.winfo_screenwidth(), w.winfo_screenheight()
        w.geometry(f"{min(760, sw - 60)}x{min(560, sh - 120)}+60+60")
        fr = ttk.Frame(w, padding=12)
        fr.pack(fill="both", expand=True)
        fr.columnconfigure(0, weight=1)
        fr.rowconfigure(1, weight=1)
        ttk.Label(fr, text=f"Лист «{rec.get('sheet', '')}», строка {rec.get('row', '')}",
                  style="Section.TLabel").grid(row=0, column=0, sticky="w")
        txt = tk.Text(fr, wrap="word", bg=self.t["field"], fg=self.t["fg"], relief="flat",
                      padx=10, pady=8, font="AppKey", tabs=("190",), spacing3=3)
        sb = ttk.Scrollbar(fr, orient="vertical", command=txt.yview)
        txt.configure(yscrollcommand=sb.set)
        txt.grid(row=1, column=0, sticky="nsew", pady=(8, 0))
        sb.grid(row=1, column=1, sticky="ns", pady=(8, 0))
        txt.tag_configure("k", foreground=self.t["muted"])
        lines = []
        for i in range(max(len(hdr), len(cells))):
            v = str(cells[i]).strip() if i < len(cells) else ""
            if not v:
                continue
            h = re.sub(r"\s+", " ", str(hdr[i])).strip() if i < len(hdr) else ""
            h = h or f"колонка {i + 1}"
            lines.append((h, v))
            txt.insert("end", h + ":", "k")
            txt.insert("end", "\t" + v + "\n")
        txt.config(state="disabled")
        ttk.Label(fr, text="Это строка из данных программы — она не зависит от фильтра в таблице Google.",
                  style="Muted.TLabel", wraplength=700).grid(row=2, column=0, columnspan=2, sticky="w", pady=(8, 0))
        btns = ttk.Frame(fr)
        btns.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(10, 0))

        def copy():
            self.root.clipboard_clear()
            self.root.clipboard_append("\n".join(f"{h}: {v}" for h, v in lines))
            self.root.update_idletasks()
        ttk.Button(btns, text="Копировать", command=copy).pack(side="left")
        ttk.Button(btns, text="Открыть таблицу в браузере",
                   command=lambda: (webbrowser.open(self._sheet_row_url(rec)), self._opened_note(rec))
                   ).pack(side="left", padx=(8, 0))
        ttk.Button(btns, text="Закрыть", command=w.destroy).pack(side="right")
        w.bind("<Escape>", lambda e: w.destroy())

    def toggle_top(self):
        self.root.attributes("-topmost", self.topmost.get())
        self._save_config()


# <<KUPER_MAP>> встроено publish.py из kuper_map.py — не править вручную, правьте kuper_map.py
try:
    import kuper_map  # noqa  (файл рядом — режим разработки)
except ImportError:
    import sys as _sys, types as _types, zlib as _zlib, base64 as _b64
    _km = _types.ModuleType("kuper_map")
    _km.__file__ = "kuper_map.py"
    exec(compile(_zlib.decompress(_b64.b64decode(
        "eNrUvWuP49iZJvg9f4UQNeiOsDKDN5EUszttiBeJkkiJul+ychIUbyLFm3iVWFULu7x92+5pT+/OYIDB7g5mPuyXxQLlsmtcXXbZ"
        "wPyCyL8wv2TOoaQIKTKyyu5272IDyJBIHp7re573eS8n8qPKix+8qGiBbvvWy0qamC/q8M6zq6uru/9498W7H7/7/O6Lyt1/fPfT"
        "u9/dffXux5W7L+++fffTd5+/+/Hd15W734GP3979Avz+4u43d79597e3z57d/QMs+O4f3n1eAS//9t1f3X1z9zVy9ytQ8Nt3f1u5"
        "+/ruV5VWEFiuUflv//fd/w5ug4q+ObT17m//268r16Dan979/O7Xd1+Dl8E7d/9Yefdv7r559xPQh9/CYpWuLN08r4Abv333F2Xj"
        "3777GWj1c1jRb0Gpr9/9/TNQ8Gd3vwSXvwEF3+sq+P6PletNGhrRW08NbzeeewP6VoHjevcT0H5Z27dw8Me+3X1VuU42tp8YEXgh"
        "s4385vbZ3b8Hnfg1fO8noN5/BO8chwZe/Qq2Dur6/DB5d99W/vuP/12lbPq/gse/rYA5+QL2CDz/FWj183d/Bwf24t3/DKu6+zWY"
        "a/isnIOfvvv75++PAXTuq7tfnGr6HRwrqBjUdAsX8JnthUGUVNaJ556+28HpmxMH/ul7EJ++bVMjNU4X0f23ZB0ZKpSR+xu2d/8w"
        "jVzXXt2GahQ/vhcZoMI4Od3dee6tkUSGcSu4hmf4yRh8r6hxRRifiqzU2KBq91d2bGj3r6/VeA1qPV16arI+fS/s0LRd45kZBR4Q"
        "Z19LowjUf2umSRoZceVYbFyOQwkCV9gZWpoE0bNnH1Xa/JkAHgQULNtPgOD9Gspu5fq///j/guttRD/ybP3V3f9z91/u/s+7//K2"
        "zd88kxsK+Ky8qlxhb6NtJixGzZU9npvdeJlv1p3EG+b1KT7U4sUVaOnuP8P9VErTb8HqQskGG+rru18CoX/c7MuK676qUbcY8byG"
        "3+J4pVK8om+ejcaN4fit1Bg/rxy/9nunr8t+XwZdKV/C62T9eaV8E2VqzPMKDdv/T6DdX4L6oQiCId9W7gUYiA/ccJ+XI4bSWzmJ"
        "5rufgXn5ybufHcT3V6XsfXWQs7uvnpebpJTMr+H9dz8+3Dnug5eg0at1koTxSwTxEvTWKm/faoGHZAni7qP4lfcnu1ef7D77k/2r"
        "T/af/Unx6pPis6tn47YkvB31J0NOGIEhvX5WAT/XV/3Q8EdQghJZDa+eP9St3iZg/W8D8Dwun8NNHUQWAmpDQO0IqPs29K2rm+fH"
        "qoQ4sivXYIBw2H/57m9vzquLjSgzols10iwbbBTX9g99bkRaqz1CgEglZRlbM2JkFkSu/vbQrbegXwj4NyorQGCnDl3Yl914aP6I"
        "E9clSJTb+u7riy78AbMFKn1znDFhOBWGYMLO5+81+uY19uZZYzLuv4X34YRe3f1bIIBADMEU/KRc0i/ACt/9/N3floj1Y3h5c/WM"
        "F5qNiTR+y/WlPqz26iNCoBiOvXoGN86L7/qBWPbdJZ7phlkBwPsWoMU12Fk3L8u5iQywZ/2KeT8TeZ6fzwRY2RjREfBiuR0/Ab8+"
        "+xMziDQD3HqFwa7BilM/j9TwLbh3rauJ+rKy2idGfFN58cPDt0NjH4FuLivXAD/KJ6DPf3bC2S+hNMNdAjTNX5VT9e7flB9gyb4C"
        "WA/mCW5euAvufv3u70pIB+8D+f/isIFOM1nulb+8++LFAfBB4Z+++2tYcdkD26zA/r1+ib+pvHpVWV0p3atD3+BPbifrE7rdLu2w"
        "CT6v7eCWhUNo98uh3dxADC0eXoI/vuoZYMF8Y5dcX4PZDKKKX7H9SnELn7h2nFzfwLb9WzcAyHZ9c2v4egybu76C2vDqBmjYXuAb"
        "NxfVwjeCpKz9sr1y5VSA15Wp6qaGEEVBdH1197/C+X1RYt5fAIT4EuLKt6VyhY1UTrru7oury3bguED3i1sI2NewuZvTbK2u/hz2"
        "r+wHGNBh8kgURd+chvLQsyd69GUJUz85rOQZ7JcQBtbl13D5fllC3y/KTfF4GY979qjYD4j4DSj/t5AxfH3JBp6iATfHoR7lHPb/"
        "KLIrw9fWbyFmxNdQwwZp8qp2i96cRPXuPxzA992PX5ZdL7v/s0qp+c9QHZKYr8DTk1CC5j8vpfmvwM2S1zxs86/ggnwJ+lsSiVu4"
        "B15fl5ffHKH9V+DVcuwQ7MFOvXlzWIgzJQyvC7BaVPnNVZPnFTfwwQ2SvKXJ5xWCvqXw8hm8iVd+8INKUV7uwCVgVNfXsHi1gtVR"
        "MNoKUiEo8KXyg4p/mKn9qRgG7r4o27xVY9tfX5dfE9U/fIkAR1H9+Br04OYG1lPeDW34FT9VWNYIZxvI9nUcaWfSAsXseSUJXdAe"
        "eHJ/P0HBDbggt14ApC7wbe36QVyTaH+5FQDrAeUvKdDt8PB5DWq/BZsR9Oy6eFU8r+xe7Z5X9q/2R8Xwe/2swZ4wgC745GoClNCL"
        "hgWoztXLypUcFLbrqgh5i159drmfShx51CVwCfXlNbh+XjnJ2/GzhJTo/S2+CnS4GtFhXz7Chvit7VngKSz0+mXtiGcf7+qM0mtd"
        "VQAEHZ7g909M8+OdXr96NH3lvrh+POFg5RP0+cMilfB17YIBwFpvKj+s4ChaUX392JGbiuGCzQ8x7L5+Y6cZYVIRyg878F8+1fL9"
        "G+Wkvc8ZgbDt3uZBtIFrANs/V7YHMDZ2ZxgE+OerSom4xu4WaK9rUP/zyuVL54gQg41l6NdRCdoRxLiSwpqV6OYIFEelGb+vNV//"
        "k9Xmpfx9XzUpgv6xqrqo5urNcYh6kPtuoOpvV3DXgEcQU6wHOcXR91X53X8qFffPofkGzL5S0fykNAkhFH4DofBLCPgAy6DJWJLw"
        "S6p/aWdCTQCR9duSrUOwPDDfElQBS/75wdKFFia0dD9/furHLyBFgM/LloFSOQfZStnF/wVC7LEL16V6+VVp63512aHSXPwFtLgP"
        "MP5LUBCOARqLp7dACfDWX0HDFSqByuED9OtLYKGeox1E75f/RNwCt5//fwk8R0JwxupOGHTZHtQwsOw9rdGCFKgOQBpCV9UMT402"
        "VzcPxT8qVxGYXqUS/XU5mXCNjnP785Kcf3EwfYADowJtcaBloTVfLt69YAH9C1UxNOp+fmQLx7ouugdk+No88628rHwCZuMzKMql"
        "Zod1fgNu+p89IkTH/e0/L0f3/LthrYSgl793w78FEvo1GOs35W3jA02jh0afV4CBdX2kY78PQhK/LyJeoNpxWYMNtP6egEJg0QCc"
        "L0kg7NWbZ2fsNNg8ZoBDIANAvg4cEFQBTSKghUClV0c6ek+SPr/nosdxg7FcBxvQPWP/ylW9la4C+QQdQN/cQLPqEVxByYRodnAM"
        "nOEV+RivvnO7nZtFf9C+++fut+Ogn9xnh6G+TVTr2nAv9Y7hAhpm3UZx6NrJ9dVnwJLFbl6/uJ+ftwk0RAz3oL/vGW1pPH0DuWjl"
        "4GAES3DYgODLgdB+9bCTIDz/+oTCJTwDzx78hFB5QOESYe9+U1YPZSZOV1BqQPfs5NI0sI8jASVuIB0pDSbIHsCNW9jbi4tbIPR2"
        "eP7+ucJ+VOh8Yq5O9uhb3Y6AM+vxHFx08rt792Tb1/fdhcJ8dfOdfYCuwLdJcFiM+NgDuBcj4xbUcx1dXf/IvvnzVfRx/APkRz/8"
        "9M+REP7S7Qx+uDb8nUQ/hG6Kj33wOz42+n49f/76X//wTbUsCcs9lIBduE19I9bUEPDvJ159Xfk4+ThFURV9U4XvVy4ruC/3sQ96"
        "+bFffejNJYu6n4kHzqQFLtj/2s2D7S9VTh5kaMlXgH335cmRDKSqoqqrlWVFEdy6H0WRZa1W5asa6Mi19mjKb93Dl6uPru6NVUgP"
        "tXIF6+/tMfPqo0+019TL+pvPwGftJVV+4oA4f3Z1Ul/v10M9Xc+jVx6vfOmdBeMPIh3YlmD5j3MAEAAC7Jt7WUyCjVE6Cq4vhKrc"
        "1mfSD+pL4GqUxY+Pr56fKY5jn8tyN5U/r+CX0gt8tIntp8aH2QgwCZ9DWxI0YgJkTQ5VQdR9fnEDe3PzWA8+2Pvf0ygY/a0aAmjU"
        "r69PZuslFwclLmbwsTvp0ADwtgMB+eQqWDlgi8cAml8DFV4aKjqQdDiOvREBFWL7gMceVgF+Amn8rPIGyG/5vHzv9has/tXBIoqC"
        "AA5fGN9CvzYULt+6PpCbo8gdzdk42QOfwfPDJ6TV4K1PPnsO/t2vq+GW2hPU+B4SJpAznVD9fAHhA+DzG8Far0o4BDhqGWClbf3q"
        "ERTqZZOXxP9paDv9xPfNQpB77zFoPz603wbrdujDyydtZP31lQ2KXAGr8myXH0EuXYHpLe9c3bzfCHCE3TcjASfv9zQD/cD/3GaU"
        "wN1/TzMhKPKHNnMQgdfnCwRr0J9d9OF8RaEH/XsWFa5gqNrRh5bwpKVgmZvD6MC3Q60nfQefgU4D9nR1KOJD74f7gdHfS/B7I3lU"
        "X1lwEgE/5QXs3ts75fPj5JW2C9x7Z8OLbSix8NEJ4x6j90Op+06VPYqhLQp+nZVKToXOSnxyZghp5fPy2Sdgde0DeyuFFm5+KFUv"
        "j5/gulz+l8fPz17DjkOMuARXeLeczkPpS5x7aO5Q6Q0co3Zv8XxTxmKBQxIGdE+B2dKAhFzqwK++Ojg2f106bQG9evbIA6wdqoSK"
        "4uojs/yBff8ILX8eC5J3VNwGiKisge5+cf0afcE0XjTVF+abT6jPbq5/9PLFp/8KBkDgzJbdhNPzAqszzAsUr9d57IUfQDB9b6RQ"
        "/Xm3VhSk4TV286AHYU+9gw/oIozxWH1qj4UGNvzIVv5jSsvjuSjHef2xXr15cTkpV49ePNkj92M9G+EVnKirw0iOWuiodeJSvz+H"
        "Ov5+nKquvy0fXp8x0dPiQh589K0fKnikl8t7J7V58MzfV3xvY1+H3rH9R/7V850MilzBe2dTeOIVR0Zy0iwXxPXifSgSYCGg1XsO"
        "iTCqctnvsuZTt89mFWJc6VwA4w2995TjpYIswy2PAyJHUOXBsydQLTsb8cF0v8ogP7l6UuVlT8PiRefNq09KEgDF60/h/P3p88qf"
        "/unNZ8B2v5in7OaxJX+hA4AH3zXKTpd4fSAWT1gS7/fo9+3NfY2nqs77AxcORhQBdb91ACQeqeL9c7jXHsnKA+bflwKSbEABaapg"
        "F1ysqfUdC2rdL6j13mpaJzVdovR7Yz+QN/D6BaM+TLhVKmdww/ZVQA6fYgIH2K4clcD7i2OdcxHI9/7lulBqhg/2ANIUC+yp95sH"
        "lNiI7kOLu3Kyd3CyreNc39OC3UHhly+wwA2nq9G+Dfr0vGLd/EGjKmv4QyYXqMRHI4uNpybykT1wrt8O3QFju75UteVmKc2xsgS0"
        "bYib37PuB9w9QOPjh6Uoj6NHbx3x/LThPjlg5stjJKREQHB1MDQOlgS4PFocV7Dz4LK0PL4zwnSYXGiDnOyTI9F8+QEu9T3Vlezm"
        "5WOV+tnNYyJRDvty/j767gSxS4v9EMf87cFbXibRQBLz81NaRwXko/37u/9wID3QmftLUOhb6EEvnboXTtw/B30BzsH4h3/2qDvv"
        "vwwrPviDwdVflFGCQ29ghPYYTD74lL8pHclf3VZOiXEHR9XBZ/XVyet76D2MHHxVvnOo8MenSMbX7/7iWPfd17ePpQZuRtOO4uQt"
        "3NKX6vE4ogMDfAijn60BLPG++H6npH6fUMK2YLXfI5zfG/A8Ce8RLZ+fyShkNFew5RIiyz1zHC24Ktv+/to/KN7H9gBOfViK7ylP"
        "rrqb0qn3mO1AXNTWT5lOD3xCWz/FJkpSzQdaCnPk4LCbgQv8v1dPwIzvnSlJbf0+obqPw8BuwgLgDRg3PbKAY80lqPneMWT6xJKf"
        "MwflPpDyBDW4J4CwrbKig5f9PvBwde+zAPr+Xo0YByfFIx/FvSYxbj48KWCZ4CuH/iZBeDYhZRv3c/LgVIW3D7rpvsIjjT6ojXKy"
        "Ti8fJxP2L4C9OEr+y8dAFrw+yveby2l5uF/6y8LH8/E9tYPXNTs5+AMs4M6P38LLa3C7HNXR+/VA9d2yrtLbo9taUrqOgPEdX5/1"
        "43Frx5yOo4Fx7se6tyUeXFSHL58Bt9jbodBq93vg42DSgKBuCPOTDm7kaxjnhOk0EKI/hSkyMCnmUxhHhSHWU44vBMhPIeYdUm4+"
        "hQHOEpW/PeSzwnSZt8pQaLbn7zV06HXZ2r++vvvFx7c/+hT6/0t98MtPYRC2jNrCnOWfgcuPbz8tQ7swEAuDC98cLwEmn1+WxcCv"
        "U7lPj7dAHPZz2P3ffVqmD90nBH0KFNJPywjwj28+jquwv6PxUBDG391fmHoIe3xKQYTTAPRGOYgyA60MRJdR4k/f/XVZ8q/L3oJu"
        "fXqIlhzKHkZZVlMOAsa/oUorY93g8gX8DVN5fv7p0a94dbg8Ts9/LZUYmKDflMoKTNw3ZR7Tbw+6CbwNfv0l/PVj8HHIqb75eHV1"
        "8qyfSeVFcOfu/7hMHzrLB6+8++khFv+TYwIsiOUAZf+fy/b+DmQe/W+nVQTJd/fz87xyaBxwgDIg+xB/P4hMmS7999CTUcrcu787"
        "duS6lLgyMevzg34+k0wQSC+JwE/K0NIvYQ3v/gb+PgbP7y3S3cmKeWC81ydt9+Ajh05wiAj3pd88+x53+IOr/uTRODm2T28+7LOT"
        "1wCEAk409FjlD8+rfKgEf3Nf68MmKgMoMC6jXYaLzl07DyIMArTJoUmIK4c4xA8rNRRenvsxPtbLGj80sAdvSyk0Z4TlLBxxmmxY"
        "bzmdIBz0cfSxX0aCrp8wTi+c9acIwf1C2eaxxhO4f2fW6gdo3u9gNPILmBJY5g3+9MMVPGsJ/beTBjRBxoG29oPpKAo2CMxauy4P"
        "DviqC8LJIdACgQuya2HxZqMtgUkeDxfgNQKkqOE18AskwKHnBBTsjW8PqZNflCmKX4MtcNr45+mq8BgE5Jdl9gLYFaBGmL/y7mdl"
        "W+O2LPQnY9BQ/YOs6KPKIfvvePjht4e5OJ4wOKDSMV/l22NmC44eduOR88LkFpAMWaZ6gqq+BF361RmDP2z0L8tkFYiuX8CR/Aa2"
        "UWJoyXABgAq9VrsnvOX7s14ZWPhgby8YMzyhAhMavinjxRBUjnhfbu0Shf7xfnLKCX2I+gPE+7PK/1Qjy9Mix0SdMov382N6dukZ"
        "ffbWD7y3bqDBvIT7YxG3ErgBNtHhoVr6g1+DFMY3z96G6+DDxcuH58WPoWI/8u7Ds0fZfgh7xvdR0ev43ht5THaJjJKAXV+9+wdY"
        "6O4rQI8exUEtI3gL+MA1JMmXTZTNlrePRcuEBlBeU7W1AYAmWR9fuAjWgU0WxLfw6a2xAzkd8XnJizSgMgkBPnxeAZmu5aGjV1fl"
        "oaOrMg3BfCLtB0wNPKpyC/tybb7Hlm2QBgqImg/GDPyskPA8QZJPmbbPvjsFMFTj+IIHfXach1jNjMt5AEAHvz81HYkXlugLxlut"
        "XN2Cy6tn788CuA3WJ7/6/WainAE99cLrslkQAIXvxeBoy1s11mz7Ven+epgcsB4nSSgbKhfk9xn9sxN1aY/Epzjdx6vrMxJyxlzg"
        "1/dpC7zxovz8Ho7yJB054BpIzgKU5OqD5hwgM78r893+pgTpv/u0jFqADQ+qOCZul125Jze/gVTz0xJzvin7W/JSSDgh8fnyBFN3"
        "vz7nOCW9eRuY58qqBJ8jTTm4Hi4TpmHu+D3jAccKTiTkMgX9voojWoF/X5RJ6A+zeyQo5xGa+zMJl++XuUz3Gv+MmD1Wt4+yBEqT"
        "8LHuBzLwwDeOpuFJfUOYeJupEci3Ti4SCuDJwX97Upb/RHJXJqGfaxxY7qTkoN4BAUGI3KfpPaUHQa11OLQEMy9/8+6nhy49tFE9"
        "NPH80u1z3ofLpL6H5b0+HnE6mCy/ujz2cXN7ithfJqhc3/7gRx/fnND66SW4p5fhEaevKrd/dnXgmCHkmPEjYnlZ7iLvrazrPf71"
        "+mTclXrmyC1fvnlESX8IE/PLJT706KReT1lZ5UmIv7qgzI+PB5TMAWrS8/ZeX6QWAfz40cuDaVYaEbc/Ajk81z969bF+c0wVCs+G"
        "Dqt48z2VHfx/n967Ab869AVu5d+WttrpC5Cgn3wKoac85nb8KAf3xbEfIAT3+uMcefHmB/d9uZjr90PjT3cyvHxYLtqRhoOtCJn4"
        "CUyO4Y77JJzzAN01yNVzs/Mg5PZCuB5owPahm48ycLaHyM6xplNUDzT3yENxlgZzLHuoBnYDtnII0MDBQJ/YOkjjk4vJD8qri7V5"
        "/XH8/E31YTbB1P6r71zds0rO5u50F07fwT8VwDOp4Eyn6x5MEmhznC1ZeGlrHd8/ijZ05J9qPFUGl+Fsfi9He3q9jDvBo30PSV3w"
        "vfNtZt27sZ5Y+veNtxC6rK4ug1gwjAarhUk7oMLPSkSGNR9QFzyB3k/oB/pAehKknjAyYnvX2+OYSrZxz1dffrc3FGz1X5dHOI9u"
        "7MOuhyz9oH6wSxOgTJwvtfxPwYYDVvMDx1FtKM3A6CHBiY3DKQ74qzzAcU+QYR7XuaSWb/2wgj5ylMKXY9cwwmtY4OGN83pOZ3MO"
        "jTx7iB1e3x88uJ+bJw6IHhblR1eArZ2fZIZJsyU1O3pt4M8nV1vg/wI75Opwgge6piE1y/CrB1e7biSq7UJHGVbmdng2LEfCAhok"
        "XS9c1bdS1SpTPqIU5O3ePPtnZd8fjM4/NP33zB58nAJ8TLW/p93xfQrwrW6UM3Kiqhey+PoT4COEHTpk5+1el5cwXe/KLZ3oD/dh"
        "sha8r9txCB7sDqkq8Ao4F9+Wfs1yhzxy4h+RB+TeAfsZhB4Pr12EOEDWzeFuWfStn3qr0kf82YPTphweuHj95t7eAnYYOGT0aOOc"
        "LLeXj0UbvSWekOyTLffPleyzej4o2feCfej47SbwSqd5gKihjXyXLD+I8L1kfvb/d/l7L4fVPC3zQRRMQy3/CsBBQl6fuefDMnR2"
        "KBVGoJNRYhv3kvTgTgsgmhzLATvQA3/EYP9I3i5C04d2HufCasHvkwh7powvN5QWwFzXR7sJ3IQZsU9aR6ftdXVSafDgRhiV/d2U"
        "++ugjTdgun6/w4fXV6e9eVSJJ6VUhubAGYvyG2gW0BEtOZQDMwJjNE/38GJDH7t2uPmwcz+g8KA9DmTh7XH7l5wacIDIMI3oFeho"
        "4JW5dOUGgaE8w7cA9Y5flWeaL9N24Sw/L6f1OQTpq88q1+DjZeXAFpDKYbDgS0kYYGrfmTF36Zc7jBO2cXKIgXI/P5zQOrJjYEt8"
        "CUwVcJj8r49v/648eAysugdD4thbIHenb1DYylG9PNP1DyN8eUKxz+6Z5tsyzAidOpfW66Wztyz4ntFw8rh9BDX9I6L/9ekI94Xt"
        "efABHo63HY7M/eODZfVVpXTB/eJgVh2t3KMpcZiDL49n6M4qfRgI8FeBoRy6+volPJBTe37YUuUtiL/4kfypPhjo5iIjCMr4gdZC"
        "XPig5XoqWvr0Ye5QKUov34vPXsL+maOylN5DUgYKd3qN/D3TQt7LfS9LApZ6tv6vYcVvgIq6DMt+53nWUp+cdfBQxxNa5Xt7eDHM"
        "MAiPw3z/7wPcT/97WSzmKV+0HNiTucT3aw0J+v3F0WopBVl7fQC1NzdP58k92fmyX1qZbHbAm8PBYSAOrx5ulU2+Pl69OXo7rp9G"
        "rSP4lbh+EKojaJ0h47GGc87+hEvyhPDakSzdo7t2ZEkH2ghzGjTts0vnZJm8cZjuh4PO3xfh+FUJVX91Olt6PHAIIOlw3gVsw+9K"
        "vbn5jtjHId538GqBPxnzN4fslov2oIsM/DmIl6ByCN0vynTcg78HHBC/rcAc1hOOgIAAOEJGocThRukvgB47cJPEqcPNb0o4Ap75"
        "56B1jCaxw+2vS/SBTsEvDkAFQhDfHiskifrpzzB9UZ56/Lb8Kzj/7nB68/RnH8p0m+NRoPKE7v044GTdB17KkHZZy5eHv6wA/0zO"
        "7bO3ba7fG71lqRoMXRw0Dez0C7TJ8GS9TP2esv1hjnZbVtAAP73RZC1MLPCNh78aNa4hgw/OnMlxDG9wc7Y9m8N7DQ3+EhsNpbHy"
        "FPg9wVh5Kkwalz88giD14yez0+aiXMhFRFUTfT7Fp+5yTjCIiVz+MIw5JwZojz9el+/TVSQ7K1PeK+qI4pNVMwMPH/1Ud/EKtrXv"
        "2Asfllf86XqSLnxQNCH33WYjnqP5dt4aopI4oBhEo6umX6/WtWDWSoj6wApnM4yoF0UVMSOmWl1ikp8xiLwIpjj4Q0aNSTBFF6Cs"
        "jkuYmkUEB0fbmQ9HY1dujPlc3owKQlvxC7UtFp1N4ajiDJMldMwwvEjveR/tFabSsFB30Wy3B/VkkoMKArYDoqMToxcliGZQsRMs"
        "2Flj0PdV2tS1ad9fRVmGRFW7b7W4hCzSoYwFxd7zpLZLiaiCemQYLbyOpoXjabiNlrt5T59s0+Z4urTIGbVqzjFCmTNrQ8zrXYIw"
        "PZUw1lMiamS7aLFyCGnXc5NWhlH5eDdbpE5CuSRKs/pYWVK0th7KGqXJWiM39Q6joOjE3KCquWtnA0SMvK6TzuQsXsecSbCiSATV"
        "bi+rWyYTxdgeoVF6b9K9Pl+lZ722NlMlqaDwrtpZiIXdDbBqTXI2egF6nGfDDsV1JFrrrdZyxJG9FVdY+Kymh6zGGms3CjphNar6"
        "eyLAMmLc8Chk5NV9TFtE3elCTskRLxEOowOZicfZtusV8+VOXBIs3dp3V9N52u7T0nI77+rEwKhZTDjPtAG9JcetfOpbDjoRMK01"
        "i7eNdKPuzW64GNVaJGW7A2LcDDpxP7amK74XBrs52BJ5QXnyKF+3J4t5tzEZ5Jooz+2GgPZ0sR8hkZrwdW2z3PmNDeIb8iKxBvOc"
        "67UUqi3Rngk+uxIima0GLShUwvLsdMwIMu4aI74ndZM2mVctRs7NxTQRJyu7I+OUlxhLc7R1lN4uBUOida8ZdqejrltFd4XTXMw1"
        "eTotlCXjrmVjH3Zif25sekptMVjyPhFP8o6kjL1gleynVjMk1/ueNplaXZmxpt3Yd1c6uxw2tnITqcnDortjMXuwJPdYsSCkabuT"
        "LQYJzc2Sxkbyu8yGMiZ6NdjT+1GzyWcZn1f1tttM22ziISa2C7WaUudyqcZoYiiK68046SyiGrUJ/U08Uxy37a6VcSzMLHXYNNxl"
        "T+h2nV7N7FOo3V5GaNvDl4LcryuGrbJ2cz8jtrqwnzXp+jKY9SQM9flJlaMGYj+frOezhUMt231Vlnv8Zhc7y1qk1Nj6bCr0hWIb"
        "RXmJSqPJtD/sktyi3X51/DMRVxCTXzAcTrPoHxsaU/ccGk+QeA+RAOpYVBfHELcgNGrz5n7idsbI+z9M3RSLE/xB2HsEi/AadoeH"
        "MAuhFULkCWIhVD6GyTyWYNl922478Frr0Fw+lXnZ6Y2LGtIPhtK+tpRHliTxA7+XETSSWrI0Xmx7iJn1jU1fGk/CHhJhfWSV9JX2"
        "uscTFGiXBP8oxLB60piyUL2ch654hEdFq/PcHtU6YwCPDW8s6wHAokhgaCJrF4P6vpXXq2YEYLYuQ4hss22CRS271DPLc4jkKCcY"
        "DBvNRRK32DG3VHy/7QlgnGY167J23nF64iqbEMlGHA62GDZiMIn0qbUm0xkWbgOcwvBiGqqu4gcF14kwxR7lo3CSKkZNWay4TrBB"
        "B2K2FPsul2QyV+1Kq0Ua1CydTi2qqfUZb8MtcSRUWk7oD8SivnPntKUUPLdjSZRHRsvIYBFWJylXE2sKIXUpe5ERPtlfZ/x44gyr"
        "9e00bI23uNVkZqJStxoRSU1nrd5er9N9RTcHqtNbBTa9wWpmnRSyqFiYktasNqiJ32YJy50WLNYppk133pj6TELo4pBCF4gQF9Q6"
        "bxFRLBVybRR1SAcnSGswI9pjIq1vaqlfk9xGpK+wuD9TakqmyI6v0WyTzqN+tTMy4qyN7mo+o/EtWmtNNHxmL6qzZhBxIq1r46bi"
        "zGPcaGy7TLs2jamBwQxGqDxYi4t4hk8Z1LGmBdkXt75dmw8zRxhsunF7FXRmgjFwtkQ4IOZdQcRzLPXshjIRVq3u2LGbIqW2e561"
        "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"
        "0eJ6YWWtiCbs842lxn6rNHW6NXGdK3ZOyxudpaXaWG95fSXTrm9OVRMzK8WVXu5g63SpOX692Owr8A/h2/sOJLWj5UiFsD8n/HWP"
        "k7sp4BbLoszB6tJKH7JK/rrt7V6oQgC40zUQ8pEjpfo3ezslUA/fAHc6jlwpfL8uTu4pbYCP7in49KbQn3cGg4cnR1ZmwNSIfr0Y"
        "unZgnW9kbVgns7p9UD6vbRbOtsAXeA99fZu3O1Zjp7eXPLoFlnrXckDYvm6b1bmz8gj4/Wa2i9XCjkxa13JzeyMjc+PTQEr2N1bb"
        "qebq9druQWt9bDdzVIUQoLOJ4+v1rdzJTbld2TzZ74EP8srRdWYcBYtmziOtx7nraSCtpcWNzevjyY2Es3d0vWTnssv7UzCmm16m"
        "nDpO7bfHHiVTu+u7jVzSHC9nLXBmGl8Hf6vEKThGrd+0K9kl2JMXp/tNZ3ZkPLUPjqiVfaDbvc1E7jyxlTvLWJPnE2s3azP2o4Oj"
        "0lxh+mT/8HZtrtK6XclepJwx8PNzTjpwtR/VrtevVyaczsZKsjG74phr19U86JNvHiXXS72DprV/vmaOr0wd9Sar64mVxZx9MbGY"
        "d4oTO49G1leLj/ZTS6lE3jHnDnPNxZ1GZgY8VsqN9tn5RHGp05i9htNYmliZHl/Mbc21is0VZ336cKZ7tD7StSZ2bLBjZjrL1yl7"
        "cjNZybfsTCqzWOmYp/byTeJmon2wbk5fb91WljZut0Dea1cS1ba9YYOZpdK9Pl6xtjpg8VnfOWl0Csnp60fOhbl7/Wi8XgAgjJPO"
        "+A4YxjadbqlXvZjs5iY3zI395a389OpSfeTcPhjbOj3fy45lZ3euE1srq73e1PXZFoRota3D9euDqc3p6cmDBLiQzM3ubh6vTyU7"
        "R2vNztL4ZDF5ax2vd6/tg/Wx7sRKCqJsdyDceX3R2t0rWbfW9NGUtXxe74F5YO34eGalcbFadI67Z83UnlncfbS91zko56zEXupm"
        "fceqZlNV8N+zDx8tZadTvaKzmILroVTYKh139+szR8frvU5lJ1W/OHTW9hpzc2uJk6Wbg/1WJ7FUthsriXomBWbAlfWdxMn5eWLl"
        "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"
    )).decode("utf-8"), "kuper_map.py", "exec"), _km.__dict__)
    _sys.modules["kuper_map"] = _km
# <</KUPER_MAP>>


if __name__ == "__main__":
    log(f"=== Запуск sheets_search {APP_VERSION} ===")
    root = tk.Tk()
    App(root)
    root.mainloop()
