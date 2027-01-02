
import os
import re
import json
import math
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

# Листы потребности по годам: переключаются в «Настройки → Данные»
YEAR_SHEETS = {"2026": {"Оффлайн": 1579328467, "Онлайн": 541221892},
               "2027": {"Оффлайн": 1016714311, "Онлайн": 1786913934}}
CURRENT_YEAR = "2026"


def set_year(year):
    global CURRENT_YEAR
    CURRENT_YEAR = year if year in YEAR_SHEETS else "2026"
    for mode, gid in YEAR_SHEETS[CURRENT_YEAR].items():
        MODES[mode]["vacancies"] = [("Лента", gid)]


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
_LVL_ADJ = r"(?:(?:нов\w*|стар\w*|базов\w*|повышенн\w*|следующ\w*|обычн\w*|ваш\w*|тарифн\w*)\s+){0,2}"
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
    # «уровень старый - 3», «старый уровень: 3», «старый - 3»
    re.compile(r"(?:ур(?:\.|ов\w*)\s*(?:оплаты\s*)?)?стар(?:ый|ому|ого|ой)\s*(?:ур(?:\.|ов\w*)\s*(?:оплаты\s*)?)?[:=\-–—]?\s*" + _LV + _LV_END, _RI),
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
    ("старый уровень", re.compile(r"стар\w+\s+ур(?:\.|ов\w*)|ур(?:\.|ов\w*)\s+стар\w+", _RI)),
    ("ночь", re.compile(r"(?<![а-я])ночь\w*|ночн\w+", _RI)),
    ("СМЗ", re.compile(r"(?<![а-я])смз(?![а-я])|самозанят\w*", _RI)),
)
_GENDER = (("мужчина", re.compile(r"мужчин\w*|(?<![а-я])муж(?:\.|(?![а-я]))|мальчик\w*", _RI)),
           ("женщина", re.compile(r"женщин\w*|(?<![а-я])жен(?:\.|(?![а-я]))|девушк\w*|девочк\w*", _RI)))
_SENT_END = re.compile(r"(?<=[а-яa-z\d])\.\s*(?=[А-ЯA-Z])|[;\n]")


def _cl_prep(text):
    """Текст комментария: без невидимых символов, обычные пробелы, ё→е, регистр сохраняем."""
    t = (text or "").translate(_NORM_TBL).replace("ё", "е").replace("Ё", "Е")
    # графики «2/2, 3/2, 4/3» — не уровни оплаты
    t = re.sub(r"(?<![\d/])(?:2/2|3/3|3/2|4/2|4/3|5/2|6/1|2/1|1/3)(?![\d/])", "§", t)
    # «… 5ур. 4. Г-2: …» — 4 это номер пункта списка, а не уровень
    t = re.sub(r"(^|[.;!?]\s+)\d{1,2}[.)](?=\s+[А-ЯЁA-Z])", r"\1§", t)
    # «+1 ур к ЧТС» — это прибавка, а не уровень
    return re.sub(r"\+\s*\d\s*ур(?:\.|ов\w*)?", " ", t)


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


_LVL_LISTS = (
    re.compile(r"(?<![\d.,/:])(?P<nums>(?:1[0-5]|[1-9])\s*\(\s*по\s*[- ]?нов[а-я]*\s*(?:1[0-5]|[1-9]))\s*\)\s*ур", _RI),
    re.compile(r"уровн[а-я]*\s+до\s+(?P<nums>(?:1[0-5]|[1-9]))\s*-?\s*(?:го|й)(?![а-я])", _RI),
    re.compile(r"ур(?:ов[а-я]*|\.)?[^.;\n]{0,25}(?:без\s+опыта|с\s+опытом)\s*[-–—:=]?\s*(?P<nums>(?:1[0-5]|[1-9]))(?![\d/]|[.:,]\d)(?!\s*(?:мес|лет|год|ч|смен|дн|-?х?\s*час))", _RI),
    re.compile(r"(?P<nums>(?<![\d.,/:])(?:1[0-5]|[1-9])(?:\s*(?:-|–|—|/|,|и(?![а-я])|или)\s*(?:1[0-5]|[1-9]))+)(?![\d])\s*(?:-?\s*(?:й|ый|ой|го|му))?\s*ур(?:\.|ов[а-я]*|(?![а-я]))", _RI),
    re.compile(r"ур(?:\.|ов[а-я]*)?\s*[:=]?\s*(?P<nums>(?<![\d.,/:])(?:1[0-5]|[1-9])(?![\d/]|[.:]\d)(?:\s*(?:-|–|—|/|,|и(?![а-я])|или)\s*(?:1[0-5]|[1-9])(?![\d/]|[.:]\d)(?!\s*(?:ч|см|р|дн|лет|тыс)))+)", _RI),
    re.compile(r"ур(?:ов[а-я]*|\.)?[^.;\n\d]{0,25}(?<![а-я])с\s+(?P<nums>(?:1[0-5]|[1-9])\s+на\s+(?:1[0-5]|[1-9]))(?![\d])(?!\s*(?:смен|ч|дн))", _RI),
    re.compile(r"ур(?:ов[а-я]*|\.)?[^.;\n\d]{0,15}был[а-я]*\s*(?P<nums>(?:1[0-5]|[1-9])(?![\d])[^.;\n\d]{0,10}стал[а-я]*\s*(?:1[0-5]|[1-9]))(?![\d])", _RI))


def comment_level_extras(text, lvl):
    """Уровни без номера: «+1 ур к ЧТС», «максимальный уровень», «повышение уровня»."""
    t = (text or "").lower().replace("ё", "е")
    out = []
    m = re.search(r"\+\s*([1-3])\s*ур", t)
    if m and lvl:
        out.append((lvl + int(m.group(1)), f"прибавка +{m.group(1)} к ЧТС"))
    if re.search(r"максимальн\w*\s+уров|уров\w*\s+максимальн", t):
        out.append((max(5, lvl or 0), "максимальный"))
    if lvl and re.search(r"повыш(?:ение|ения|ить|им)\s+уровн(?!\w*\s+до\s+\d)", t):
        out.append((lvl + 1, "возможное повышение"))
    return out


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
    for rx in _LVL_LISTS:
        for m in rx.finditer(t):
            for d in re.findall(r"\d+", m.group("nums")):
                found.append([m.start(), m.end(), int(d), ""])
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
        if not extra and re.search(r"стар(?:ый|ому|ого|ой)", t[st:en], _RI):
            extra = "старый уровень"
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
    # «250р в час», «250 р/ч» без слова «ставка» перед числом (как в расширении)
    per_hour = re.compile(r"(?<!\d)([1-9]\d\d)\s*(?:р|руб[а-я]*)\.?\s*(?:/|в)\s*(?:ч|час)", _RI)
    for m in [*per_hour.finditer(t), *_RATE_IN_TEXT.finditer(t),
              *re.finditer(r"чтс\s*[:=\-–—]\s*(\d{3})(?![\d/]|[.:]\d)", t, _RI)]:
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
APP_VERSION = "2027.01.02.1437"      # publish.py ставит новую версию при каждой публикации
UPDATE_SHEET = ""      # ID таблицы с обновлениями: publish.py подставляет сам из publish_target.txt
UPDATE_URL = "https://raw.githubusercontent.com/SlivGoChan/TVS/main/sheets_search.py"        # ссылка на обновления (GitHub): publish.py подставляет сам из publish_target.txt
UPDATE_PUBKEY = "-----BEGIN RSA PUBLIC KEY-----\nMIIBCgKCAQEAqFCQO043OKunSKsI2n4Z3NzmvCDec9GVXIKqs/ZUnJvNZk3PU6Gc\nUlOSY21aUOqigLZjSUBZwWXOV+MOA54FjvcwAAyl4Bkh9bUYf4vhY9so5utG1UaU\nsHl0J0UjnIl5XZFmoHjd2Vo4oBZL/MAW/qC83f/sJDJ8ks+/jZqbVyIfdJAcqp/F\nJqJjYcSjejUDlEMAdMll+CCcUhg9yaoSC01xwiBClgRf5XL2i/f/Wsbkx/y53X3b\nD38o1OTkIDZQZPkzVCVWxIptaDG/2aRYOTcdwaBncttaLuKUbE6jWsbbCz17UKCe\nMoPlHqXDuuPgQKg0iF+dMN+0CuQnjEeiKQIDAQAB\n-----END RSA PUBLIC KEY-----"     # открытый ключ проверки подписи: publish.py подставляет сам (без пересборки exe)
# Автообновление: как часто (в секундах) заново читать все Google-таблицы.
AUTO_REFRESH_SEC = 300
WINDOW_SIZE = "640x860+20+20"     # окно «сбоку»: средний размер
# Настройки вида (меняются в «Настройки → Вид»): множитель шрифта и отступов кнопок.
UI = {"font": 0.9, "pad": 0.55, "dense": False}
PAD_CHOICES = {"Компактные": 0.55, "Обычные": 1.0, "Крупные": 1.3}
# Расстояние между строками «Ключевых полей» (пикселей при масштабе 100%)
KEYGAP_CHOICES = {"Плотно": 0, "Компактно": 1, "Обычно": 3, "Свободно": 5}
FONT_CHOICES = [70, 80, 90, 100, 110, 120, 130, 140, 150]
WIN_PRESETS = {"Авто (под размер экрана)": (0, 0), "Маленькое (520×700)": (520, 700),
               "Среднее (640×860)": (640, 860), "Большое (780×1000)": (780, 1000)}
AUTO_PRESET = "Авто (под размер экрана)"


def screen_fit(root, w, h):
    """Размер окна, который помещается на экране (с запасом под заголовок окна и панель задач).
    На ноутбуках с масштабом 125–150% логическая высота экрана ~700 пикселей — окно 860 туда не влезает."""
    try:
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
    except Exception:
        return w, h
    return max(420, min(w, sw - 30)), max(420, min(h, sh - 95))


def preset_size(root, name):
    w, h = WIN_PRESETS.get(name, (640, 860))
    try:
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
    except Exception:
        sw, sh = 1280, 900
    if name == AUTO_PRESET or not w:
        # На обычных мониторах сохраняем прежний компактный размер окна.
        # На низком экране ноутбука используем всю доступную область.
        w, h = (sw - 30, sh - 95) if sh < 850 else ((780, 1000) if sh >= 1150 else (640, 860))
    elif name == "Среднее (640×860)" and sw >= 1200 and sh < 850:
        # Для ноутбука с небольшой высотой экрана разворачиваем окно,
        # чтобы горизонтально разделённые панели не оказались тесными.
        w, h = sw - 30, sh - 95
    return screen_fit(root, w, h)
BASE_W, BASE_H = 640, 860         # при таком размере шрифт 100%, дальше масштабируется


def tree_row_h():
    # считаем от реальной высоты шрифта: тогда строки не наезжают при масштабе Windows 125–200%
    line = tkfont.nametofont("AppTree").metrics("linespace")
    return line + (4 if UI.get("dense") else max(8, line // 2))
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

SCOPES = ["https://www.googleapis.com/auth/spreadsheets.readonly",
          "openid", "https://www.googleapis.com/auth/userinfo.email"]   # почта — для «Настроек»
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
    "AppHead": (9, "bold"), "AppTree": (11, "normal"), "AppKey": (10, "normal"),
    "AppKeyBold": (10, "bold"), "AppBrand": (15, "bold"), "AppSearch": (13, "normal"),
}


def ensure_fonts(root):
    for name, (size, weight) in FONT_SPECS.items():
        try:
            tkfont.nametofont(name)
        except tk.TclError:
            # не tkfont.Font(): без сохранённой ссылки Python сразу удаляет такой шрифт
            root.tk.call("font", "create", name, "-family", FONT, "-size", size, "-weight", weight)


# Стандартные шрифты Tk: ими пишутся поля ввода, выпадающие списки, меню и подсказки.
TK_FONTS = ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkTooltipFont", "TkFixedFont")


def sync_tk_fonts():
    size = tkfont.nametofont("App").cget("size")
    for name in TK_FONTS:
        tkfont.nametofont(name).configure(size=size, family="Consolas" if name == "TkFixedFont" else FONT)


def scale_fonts(scale):
    for name, (size, _w) in FONT_SPECS.items():
        try:
            tkfont.nametofont(name).configure(size=max(9, round(size * scale)))
        except tk.TclError:
            pass
    sync_tk_fonts()

THEMES = {
    "Светлая": {
        "bg": "#f4f5f9", "fg": "#1c2030", "field": "#ffffff", "muted": "#586078",
        "head": "#e6e9f4", "sel": "#d8e0ff", "sel_fg": "#1c2030",
        "border": "#c2c7da", "btn": "#e2e5f1", "btn_border": "#c2c7da",
        "accent": "#4f5bd5", "accent_fg": "#ffffff", "accent_hover": "#434ec0",
        "ok": "#15803d", "err": "#c62828", "okey": "#c026d3", "warn": "#b45309",
    },
    "Тёмная": {
        "bg": "#141518", "fg": "#e7e9f0", "field": "#202226", "muted": "#8a91a4",
        "head": "#24262b", "sel": "#22345f", "sel_fg": "#ffffff",
        "border": "#2d2f35", "btn": "#292b31", "btn_border": "#292b31",
        "accent": "#4f7cff", "accent_fg": "#ffffff", "accent_hover": "#6e93ff",
        "ok": "#4ade80", "err": "#ff7b7b", "okey": "#ff7ad9", "warn": "#ffb347",
    },
}


_ROUND_IMAGES = {}


def _round_image(color, bg, r=8):
    """Широкая картинка кнопки: середина большая, поэтому Tk повторяет её всего несколько раз."""
    if (color, bg) in _ROUND_IMAGES:
        return _ROUND_IMAGES[(color, bg)]
    w, h = 2 * r + 240, 2 * r + 16
    img = tk.PhotoImage(width=w, height=h)
    img.put(color, to=(0, 0, w, h))
    rgb = lambda c: [int(c[i:i + 2], 16) for i in (1, 3, 5)]
    a, b = rgb(color), rgb(bg)
    for y in range(r):                      # по точкам считаются только уголки
        for x in range(r):
            inside = sum((x + sx - r) ** 2 + (y + sy - r) ** 2 <= r * r
                         for sx in (.17, .5, .83) for sy in (.17, .5, .83))
            mix = "#%02x%02x%02x" % tuple(round(p * inside / 9 + q * (1 - inside / 9)) for p, q in zip(a, b))
            for px in (x, w - 1 - x):
                for py in (y, h - 1 - y):
                    img.put(mix, to=(px, py, px + 1, py + 1))
    _ROUND_IMAGES[(color, bg)] = img
    return img


def _outline_image(line, bg, r=10):
    """Карточка-рамка: фон окна внутри, тонкая скруглённая линия по краю."""
    if ("outline", line, bg) in _ROUND_IMAGES:
        return _ROUND_IMAGES[("outline", line, bg)]
    w, h = 2 * r + 240, 2 * r + 16
    img = tk.PhotoImage(width=w, height=h)
    img.put(line, to=(0, 0, w, h))
    img.put(bg, to=(1, r, w - 1, h - r))
    img.put(bg, to=(r, 1, w - r, h - 1))
    for y in range(r):
        for x in range(r):
            d = ((x + .5 - r) ** 2 + (y + .5 - r) ** 2) ** .5
            color = line if r - 1.2 <= d <= r + .2 else bg
            for px in (x, w - 1 - x):
                for py in (y, h - 1 - y):
                    img.put(color, to=(px, py, px + 1, py + 1))
    _ROUND_IMAGES[("outline", line, bg)] = img
    return img


def round_buttons(style, t):
    bg = t["bg"]
    kinds = (  # стиль, тип, обычная, наведение, нажата/выбрана
        ("TButton", "Button", t["btn"], t["sel"], t["sel"]),
        ("Accent.TButton", "Button", t["accent"], t["accent_hover"], t["accent_hover"]),
        ("Mode.Toolbutton", "Toolbutton", t["btn"], t["sel"], t["accent"]),
    )
    for name, kind, normal, hover, down in kinds:
        element = "R_" + "_".join(c.lstrip("#") for c in (normal, hover, down, bg)) + "." + name
        if element not in style.element_names():
            style.element_create(
                element, "image", _round_image(normal, bg),
                ("disabled", _round_image(t["btn"], bg)),
                ("pressed", _round_image(down, bg)),
                ("selected", _round_image(down, bg)),
                ("active", _round_image(hover, bg)),
                border=8, width=20, height=20, sticky="nswe")
        style.layout(name, [(element, {"sticky": "nswe", "children": [
            (kind + ".padding", {"sticky": "nswe", "children": [
                (kind + ".label", {"sticky": "nswe"})]})]})])
        style.configure(name, background=bg)
        style.map(name, background=[(st, bg) for st in ("disabled", "pressed", "selected", "active")])
    style.map("Mode.Toolbutton", foreground=[("selected", t["accent_fg"]), ("active", t["sel_fg"])])

    box = "RBox_" + "_".join(c.lstrip("#") for c in (bg, t["field"], t["head"]))
    if box not in style.element_names():
        style.element_create(box, "image", _round_image(t["field"], bg),
                             ("focus", _round_image(t["head"], bg)),
                             border=8, width=20, height=20, sticky="nswe")
    style.layout("TEntry", [(box, {"sticky": "nswe", "children": [
        ("Entry.padding", {"sticky": "nswe", "children": [("Entry.textarea", {"sticky": "nswe"})]})]})])
    style.layout("TCombobox", [(box, {"sticky": "nswe", "children": [
        ("Combobox.downarrow", {"side": "right", "sticky": "ns"}),
        ("Combobox.padding", {"sticky": "nswe", "children": [("Combobox.textarea", {"sticky": "nswe"})]})]})])
    for name in ("TEntry", "TCombobox"):
        style.configure(name, background=bg)

    # карточка вокруг ключевых полей
    keys = "RKeys_" + bg.lstrip("#") + t["btn_border"].lstrip("#")
    if keys not in style.element_names():
        style.element_create(keys, "image", _outline_image(t["muted"], bg),
                             border=10, width=24, height=24, sticky="nswe")
    style.layout("Card.TFrame", [(keys, {"sticky": "nswe"})])
    style.configure("Card.TFrame", background=bg)

    # вкладки настроек в цветах темы
    style.configure("TNotebook", background=bg, bordercolor=bg, lightcolor=bg, darkcolor=bg)
    style.configure("TNotebook.Tab", background=t["btn"], foreground=t["muted"], padding=(10, 6),
                    bordercolor=bg, lightcolor=t["btn"], darkcolor=t["btn"])
    style.map("TNotebook.Tab", background=[("selected", t["accent"])], foreground=[("selected", t["accent_fg"])],
              lightcolor=[("selected", t["accent"])], darkcolor=[("selected", t["accent"])])

    # подложки таблиц и полосы «База актуальна»
    banner = str(style.lookup("Banner.TFrame", "background") or t["field"])
    for style_name, color, pad, inner in (
            ("Treeview", t["field"], 6, [("Treeview.padding", {"sticky": "nswe", "children": [
                ("Treeview.treearea", {"sticky": "nswe"})]})]),
            ("Banner.TFrame", banner, 0, [])):
        if not (color.startswith("#") and len(color) == 7):
            continue
        card = "RCard_" + color.lstrip("#") + bg.lstrip("#") + "." + style_name
        if card not in style.element_names():
            style.element_create(card, "image", _round_image(color, bg),
                                 border=8, width=20, height=20, padding=pad, sticky="nswe")
        style.layout(style_name, [(card, {"sticky": "nswe", "children": inner})])
    for bar in ("Vertical.TScrollbar", "Horizontal.TScrollbar"):
        style.configure(bar, background=t["btn"], troughcolor=t["field"], bordercolor=t["field"],
                        lightcolor=t["btn"], darkcolor=t["btn"], arrowcolor=t["muted"])
        style.map(bar, background=[("disabled", t["field"]), ("active", t["sel"])],
                  arrowcolor=[("disabled", t["field"])])


_SIZES = None


def load_sizes():
    """Размеры, выставленные мышью: ширины колонок и высота списка."""
    global _SIZES
    if _SIZES is None:
        try:
            with open(os.path.join(BASE, "sizes.json"), encoding="utf-8") as f:
                _SIZES = json.load(f)
        except (OSError, ValueError):
            _SIZES = {}
    return _SIZES


def save_size(key, value):
    data = load_sizes()
    data[key] = value
    try:
        with open(os.path.join(BASE, "sizes.json"), "w", encoding="utf-8") as f:
            json.dump(data, f)
    except OSError:
        pass


def calm(widget, func, ms=140):
    """Пока окно тянут или идёт анимация Windows, ждём; пересчитываем один раз в конце."""
    job = [None]

    def later(event=None):
        if job[0]:
            widget.after_cancel(job[0])

        def run():
            job[0] = None
            if widget.winfo_exists():
                func(event)
        job[0] = widget.after(ms, run)
    return later


def char_px():
    """Ширина одной цифры текущим шрифтом: в этих единицах хранятся ширины колонок."""
    import tkinter.font as tkfont
    return max(1, tkfont.nametofont("AppBold").measure("0"))


def apply_theme(root, name):
    # Перекрашивает всё окно. База — clam: цвета работают в обеих темах.
    t = THEMES.get(name, THEMES["Тёмная"])
    ensure_fonts(root)
    sync_tk_fonts()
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
    style.configure("KeyWarn.TLabel", font="AppKeyBold", foreground=t["warn"])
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
                    bordercolor=t["btn_border"], lightcolor=t["btn"], darkcolor=t["btn"],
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
                    bordercolor=t["btn_border"], lightcolor=t["btn"], darkcolor=t["btn"],
                    padding=(10, 4), relief="flat", focuscolor=t["btn"])
    style.map("Mode.Toolbutton",
              background=[("selected", t["accent"]), ("active", t["sel"])],
              foreground=[("selected", t["accent_fg"]), ("active", t["sel_fg"])],
              bordercolor=[("selected", t["accent"]), ("active", t["sel"])],
              lightcolor=[("selected", t["accent"]), ("active", t["sel"])],
              darkcolor=[("selected", t["accent"]), ("active", t["sel"])])

    style.configure("Small.TButton", padding=(8, 3))
    style.configure("TPanedwindow", background=t["bg"])
    style.configure("Title.TLabel", font="AppBold")
    style.configure("NavLine.TFrame", background=t["bg"])
    style.configure("NavLineOn.TFrame", background=t["accent"])
    for nm, color in (("Nav.TButton", t["muted"]), ("NavOn.TButton", t["accent"])):
        style.layout(nm, [("Button.padding", {"sticky": "nswe", "children": [
            ("Button.label", {"sticky": "nswe"})]})])
        style.configure(nm, background=t["bg"], foreground=color, padding=(4, 6), anchor="center")
        style.map(nm, background=[("active", t["field"])], foreground=[("active", t["fg"])])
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
                    rowheight=tree_row_h(), borderwidth=1, font="AppTree")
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
    dense_k = 0.75 if UI.get("dense") else 1.0          # плотный режим: кнопки и поля ещё компактнее

    def P(a, b):
        return (max(2, round(a * UI["pad"] * dense_k)), max(1, round(b * UI["pad"] * dense_k)))
    style.configure("TButton", padding=P(10, 6))
    style.configure("Accent.TButton", padding=P(10, 4))
    style.configure("Mode.Toolbutton", padding=P(10, 4))
    style.configure("Small.TButton", padding=P(8, 3))
    style.configure("TEntry", padding=max(2, round(6 * UI["pad"] * dense_k)))
    style.configure("TCombobox", padding=max(2, round(5 * UI["pad"] * dense_k)))
    style.configure("Treeview.Heading", padding=P(8, 5))
    try:
        round_buttons(style, t)
    except Exception as e:          # не вышло — останутся обычные кнопки
        log(f"Скруглённые кнопки не включились: {e}")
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


def fix_query_typos(words, vocab):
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


LOGIN_HOOK = None          # App подставляет функцию, чтобы показать причину входа в строке состояния


def _login_say(msg):
    log(msg)
    try:
        if LOGIN_HOOK:
            LOGIN_HOOK(msg)
    except Exception:
        pass


class LoginNeeded(Exception):
    """Нет входа в Google: окно открываем только по кнопке в настройках."""


def get_service(interactive=False):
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
                creds = Credentials.from_authorized_user_info(info_, info_.get("scopes") or SCOPES[:1])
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
                why = ("Google попросил войти заново: вход устарел или отозван. Если это повторяется раз в неделю — "
                       "в Google Cloud приложение стоит в режиме «Testing» (там вход живёт 7 дней), переведите его "
                       "в «In production».") if "invalid_grant" in str(e) else f"Google попросил войти заново ({e})"
                _login_say(why)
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
        if not interactive:                     # само окно входа не выскакивает
            raise LoginNeeded("войдите в Google: Настройки → Данные → «Войти в Google»")
        if not os.path.exists(CREDS_FILE):
            raise FileNotFoundError(
                "Не найден credentials.json рядом с программой")
        flow = InstalledAppFlow.from_client_secrets_file(CREDS_FILE, SCOPES)
        _login_say("Открываю браузер для входа в Google — подтвердите вход (ждёт 5 минут)…")
        try:
            creds = flow.run_local_server(port=0, timeout_seconds=300)
        except TypeError:                       # старая версия библиотеки без timeout_seconds
            creds = flow.run_local_server(port=0)
        _save_token(creds)
    _CREDS = creds
    return build("sheets", "v4", credentials=creds, cache_discovery=False)


def account_email():
    """Почта, под которой выполнен вход; "" — узнать не удалось (старый вход или нет сети)."""
    if _CREDS is None:
        return ""
    try:
        from google.auth.transport.requests import AuthorizedSession
        r = AuthorizedSession(_CREDS).get("https://www.googleapis.com/oauth2/v3/userinfo", timeout=8)
        return r.json().get("email", "") if r.ok else ""
    except Exception:
        log("Не удалось узнать почту входа", exc=True)
        return ""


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
    for book, gid in OFF_SHEETS:
        key = f"{book}|{gid}"
        if key in SHEET_STATUS:          # оставляем в списке, чтобы можно было включить обратно
            new[key] = dict(SHEET_STATUS[key], state="off", sec=0, why="")
    SHEET_STATUS = new
    try:
        tmp = SHEET_STATUS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(new, f, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, SHEET_STATUS_FILE)
    except Exception:
        log("Не удалось сохранить состояние данных", exc=True)


_SHEET_RECORDS = {}      # (книга, gid) -> (отпечаток данных листа, записи): неизменившиеся листы не пересобираются


SKIP_MODES = set()    # вкладки, которые не загружаем
OFF_SHEETS = set()    # (книга, gid): листы, отключённые галочкой в «Состоянии данных»


def load_all(service, progress=None, errors=None, previous=None):
    # Параллельная загрузка листов. Упавшие листы перезапрашиваются (до 3 попыток), а если
    # лист так и не загрузился — берём его из прошлой загрузки, а не теряем всю базу.
    all_sheets = set()
    for mode in [c for m, c in MODES.items() if m not in SKIP_MODES]:
        all_sheets.update(mode["vacancies"])
        all_sheets.update(mode["rates"])
    off = all_sheets & OFF_SHEETS
    all_sheets -= off
    if errors is None:
        errors = []
    previous = [r for r in (previous or []) if (r["book"], r["gid"]) not in off]
    t_all = time.monotonic()
    needed = {book for book, _gid in all_sheets}      # книгу без включённых листов не запрашиваем
    books = [b for b in SPREADSHEETS.items() if b[0] not in SKIP_MODES and b[0] in needed]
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
        if header and str(header[0]).replace(" ", "").isdigit() and props["sheetId"] == YEAR_SHEETS["2027"]["Оффлайн"]:
            header = []                      # в оффлайне 2027 нет шапки: первая строка — уже вакансия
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


def save_leads_txt(items):
    """Читаемая копия записей: папка «Записи» рядом с программой."""
    try:
        folder = os.path.join(BASE, "Записи")
        os.makedirs(folder, exist_ok=True)
        with open(os.path.join(folder, "записи.txt"), "w", encoding="utf-8-sig") as f:
            for x in sorted(items, key=lambda x: x["ts"], reverse=True):
                when = time.strftime("%d.%m.%Y %H:%M", time.localtime(x["ts"]))
                parts = (when, x.get("project"), x.get("id"), x.get("note"), x.get("url"))
                f.write(" · ".join(str(v) for v in parts if v) + "\n")
    except Exception:
        log("Не удалось сохранить записи в txt", exc=True)


def save_leads(items):
    try:
        tmp = LEADS_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"v": 1, "items": items}, f, ensure_ascii=False, indent=0)
        os.replace(tmp, LEADS_FILE)
        save_leads_txt(items)
        return True
    except Exception:
        log("Не удалось сохранить записи", exc=True)
        return False


# ---------------- автообновление программы ----------------
UPDATE_APP_PATH = os.environ.get("TVS_APP_PATH", "")      # путь запущенного .py (его задаёт лаунчер)


def bad_versions_file():
    return os.path.join(os.path.dirname(UPDATE_APP_PATH), "bad_versions.txt") if UPDATE_APP_PATH else ""


def read_bad_versions():
    """Версии, на которые не надо обновляться (после отката или если не запустились): общий файл с лаунчером."""
    try:
        with open(bad_versions_file(), encoding="utf-8") as f:
            return {x.strip() for x in f if x.strip()}
    except OSError:
        return set()


def file_app_version(path):
    try:
        with open(path, encoding="utf-8-sig") as f:
            m = re.search(r'^APP_VERSION\s*=\s*"([^"]+)"', f.read(), re.M)
        return m.group(1) if m else ""
    except OSError:
        return ""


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


def read_update_source(src, timeout=8, fresh=False):
    """Папка (или путь к sheets_search.py) либо ссылка http(s) на файл. -> (байты файла, байты подписи, ошибка)."""
    try:
        src = (src or "").strip().strip('"')
        if not src:
            return None, None, "источник не задан"
        if re.match(r"https?://", src, re.I):
            def get(u):
                req = urllib.request.Request(u, headers={"User-Agent": "TochnoVSrok-updater",
                                                         "Accept": "application/vnd.github.raw+json"})
                with urllib.request.urlopen(req, timeout=timeout) as r:
                    return r.read()
            # прямая ссылка GitHub отдаёт старый файл ещё ~5 минут после публикации, API — свежий
            m = re.match(r"https://raw\.githubusercontent\.com/([^/]+)/([^/]+)/([^/]+)/([^?]+)$", src)
            api = f"https://api.github.com/repos/{m[1]}/{m[2]}/contents/{m[4]}" if m and fresh else ""
            try:
                if not api:
                    raise OSError
                data, sig = get(f"{api}?ref={m[3]}"), get(f"{api}.sig?ref={m[3]}")
            except OSError:                              # не GitHub или исчерпан лимит запросов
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


def update_extension():
    """Скачивает подписанное расширение рядом с обновлением программы и раскладывает в папку TVS_расширение."""
    import io
    import zipfile
    if not re.match(r"https?://", UPDATE_URL or "", re.I):
        return
    url = UPDATE_URL.rsplit("/", 1)[0] + "/extension.zip"
    seen = os.path.join(BASE, "extension_update.sig")
    try:                                    # сначала маленькая подпись: не изменилась — архив не качаем
        with urllib.request.urlopen(url + ".sig", timeout=15) as r:
            new_sig = r.read()
        if os.path.isdir(os.path.join(BASE, "TVS_расширение")) and os.path.exists(seen):
            with open(seen, "rb") as f:
                if f.read() == new_sig:
                    return
    except OSError:
        return
    data, sig, err = read_update_source(url, timeout=30)
    if err or not verify_signature(data, sig, load_update_pubkey()):
        log(f"Расширение не обновлено: {err or 'неверная подпись'}")
        return
    try:
        dest = os.path.join(BASE, "TVS_расширение")
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            mark = os.path.join(dest, "version.txt")
            if os.path.exists(mark):
                with open(mark, "rb") as f:
                    if f.read() == z.read("version.txt"):
                        with open(seen, "wb") as out:
                            out.write(new_sig)
                        return
            names = sorted(z.namelist(), key=lambda n: n == "version.txt")     # метку версии пишем последней
            for name in names:
                path = os.path.normpath(os.path.join(dest, name))
                if not path.startswith(dest + os.sep) or name.endswith("/"):
                    continue
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "wb") as f:
                    f.write(z.read(name))
        with open(seen, "wb") as f:
            f.write(new_sig)
        _share_districts_now()                # свои районы не должны пропасть после обновления
        log("Расширение обновлено: " + dest)
    except Exception:
        log("Не удалось обновить расширение", exc=True)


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
_FROM_TO = re.compile(r"(?<![а-я])с\s*(\d{1,2})(?:[:.]\d{2})?\s*(?:ч\.?\s*)?до\s*(\d{1,2})(?:[:.]\d{2})?(?!\d)", re.I)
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
    # «с 20-08ч»: 08 — конец смены, а не длительность
    m = next((x for x in _HOURS_WORD.finditer(t)
              if not re.search(r"(?:[-–—]|(?<![а-я])с|\d\s*(?:ч\.?\s*)?до)\s*$", t[:x.start()])), None)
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
    cut = 0
    # «по 11 часов с 08-20»: перерыв в этих часах уже вычтен
    said = re.search(r"по\s*(\d{1,2})\s*час", graph or "")
    span = re.search(r"(?<![\d./])(\d{1,2})(?:[:.]\d\d)?\s*(?:-|–|—|до)\s*(\d{1,2})", graph or "")
    net = bool(said and span and (int(span[2]) - int(span[1])) % 24 == int(said[1]) + 1)
    if hrs > 4 and not net:                  # перерыв не оплачивается
        hrs -= A.get("break", 0)
        cut = A.get("break", 0)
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
    if cut:
        sched += f" ({hrs + cut:g} ч − {cut:g} ч перерыв)"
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


def setup_warp():
    """Переводит установленный Cloudflare WARP в режим прокси. -> (получилось, что сообщить)."""
    import shutil
    import subprocess
    exe = shutil.which("warp-cli") or os.path.join(os.environ.get("ProgramFiles", r"C:\Program Files"),
                                                   "Cloudflare", "Cloudflare WARP", "warp-cli.exe")
    if not os.path.exists(exe):
        return False, "Cloudflare WARP не установлен. Установите его и нажмите кнопку ещё раз."

    def run(*args):
        return subprocess.run([exe, "--accept-tos", *args], capture_output=True, text=True, errors="replace",
                              timeout=30, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    try:
        run("registration", "new")               # уже зарегистрирован — команда просто откажет
        for args in (("mode", "proxy"), ("proxy", "port", "40000"), ("connect",)):
            r = run(*args)
            if r.returncode:
                return False, f"WARP не принял команду «{' '.join(args)}»: {(r.stderr or r.stdout).strip()[:150]}"
    except Exception as e:
        log("Настройка WARP не удалась", exc=True)
        return False, f"Не удалось настроить WARP: {type(e).__name__}"
    return True, "WARP настроен. Нажмите «Проверить»."


def serve_extension(install):
    """Кнопка «Установить» в расширении обновляет и программу: слушаем только этот компьютер."""
    from http.server import BaseHTTPRequestHandler, HTTPServer

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            origin = self.headers.get("Origin", "")
            ok = self.path == "/update" and origin.startswith("chrome-extension://")   # сайтам нельзя
            self.send_response(200 if ok else 403)
            if ok:
                self.send_header("Access-Control-Allow-Origin", origin)
            self.end_headers()
            if ok:
                install()

        def log_message(self, *args):
            pass

    try:
        server = HTTPServer(("127.0.0.1", 47615), Handler)
    except OSError:
        log("Порт связи с расширением занят: кнопка в расширении обновит только расширение")
        return
    threading.Thread(target=server.serve_forever, daemon=True).start()


def mark_install():
    """Пометка расширению: обновление уже одобрено в программе, перезагрузиться без вопроса."""
    folder = os.path.join(BASE, "TVS_расширение")
    try:
        if os.path.isdir(folder):
            with open(os.path.join(folder, "install.txt"), "w") as f:
                f.write(str(int(time.time())))
    except OSError:
        log("Не записалась пометка для расширения", exc=True)


class PopupMenu(tk.Menu):
    """Меню правой кнопки, в конце которого всегда есть «Сообщить об ошибке»."""
    report = None

    def tk_popup(self, x, y, entry=""):
        last = self.index("end")
        if PopupMenu.report and (last is None or self.type(last) != "command"
                                 or self.entrycget(last, "label") != "Сообщить об ошибке"):
            if last is not None:
                self.add_separator()
            self.add_command(label="Сообщить об ошибке", command=PopupMenu.report)
        super().tk_popup(x, y, entry)


def effective_proxy(mode, url):
    # mode: auto — системный прокси Windows (если включён), manual — свой, off — без прокси
    if mode == "off":
        return ""
    if mode == "warp":               # WARP в режиме прокси: через него идёт только эта программа
        return "http://127.0.0.1:40000"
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


IPS_FILE = os.path.join(BASE, "sheets_search_ips.json")
IPS_TTL = 12 * 3600


def load_saved_ips():
    """Рабочие адреса Google с прошлого запуска (не старше 12 часов): старт без ожидания проверки."""
    global _LAST_PROBE
    try:
        with open(IPS_FILE, encoding="utf-8") as f:
            d = json.load(f)
        if time.time() - float(d.get("t", 0)) > IPS_TTL:
            return False
        ips = d.get("ips") or {}
        if not all(ips.get(h) for h in PROBE_HOSTS):
            return False
        _GOOD_IPS.update({h: list(ips[h]) for h in PROBE_HOSTS})
        _LAST_PROBE = time.monotonic()
        log("[адреса] взяты сохранённые с прошлого запуска — проверку пропускаю")
        return True
    except Exception:
        return False


def save_ips():
    try:
        if _GOOD_IPS and all(_GOOD_IPS.get(h) for h in PROBE_HOSTS):
            with open(IPS_FILE, "w", encoding="utf-8") as f:
                json.dump({"t": time.time(), "ips": {h: _GOOD_IPS[h] for h in PROBE_HOSTS}}, f)
    except Exception:
        pass


def forget_saved_ips():
    try:
        os.remove(IPS_FILE)
    except OSError:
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


_SHARE_TIMER = None


def share_districts():
    """Передача районов расширению — не чаще раза в минуту и в фоне, чтобы окно не подвисало."""
    global _SHARE_TIMER
    if _SHARE_TIMER is None or not _SHARE_TIMER.is_alive():
        _SHARE_TIMER = threading.Timer(60, _share_districts_now)
        _SHARE_TIMER.daemon = True
        _SHARE_TIMER.start()


def _share_districts_now():
    """Передаёт найденные районы расширению рядом с программой (папка TVS_расширение)."""
    folder = os.path.join(BASE, "TVS_расширение")
    if not os.path.isdir(folder):
        return
    path = os.path.join(folder, "sheets_search_districts.json")
    try:
        merged = {}
        if os.path.exists(path):
            with open(path, encoding="utf-8") as f:
                merged = json.load(f)
        for key, res in list(_DISTRICTS.items()):       # пустым ответом найденное не затираем
            if res.get("d") or res.get("s") or res.get("lat") is not None or key not in merged:
                merged[key] = res
        with open(path + ".tmp", "w", encoding="utf-8") as f:
            json.dump(merged, f, ensure_ascii=False)
        os.replace(path + ".tmp", path)
    except Exception:
        log("Не удалось передать районы расширению", exc=True)


def save_districts():
    try:
        tmp = DISTRICT_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(_DISTRICTS, f, ensure_ascii=False)
        os.replace(tmp, DISTRICT_FILE)
    except Exception:
        log("Не удалось сохранить кэш районов", exc=True)
    share_districts()


def _clean_geo_address(address, city):
    a = re.sub(r"\b\d{6}\b", "", address or "")
    a = re.sub(r"(?i)\b(рф|россия|российская федерация)\b,?", "", a)
    a = re.sub(r"\(.*?\)", "", a)                      # ориентиры в скобках
    a = re.sub(r"(?i)\b(тц|трц|тк|трк)\b.*$", "", a)     # хвост «ТЦ …»
    a = re.sub(r"\s+", " ", a).strip(" ,;")
    if city and norm(city) not in norm(a):
        a = f"{city}, {a}"
    return a


GEO_VER = 6                      # новая цепочка провайдеров: старые отрицательные результаты перепроверяются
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


NEED_COORDS = False      # включены расстояния: доискиваем координаты и там, где район уже есть


def geo_fresh(res, city=""):
    """Нужно ли перепроверять запись кэша районов."""
    if not isinstance(res, dict):
        return False
    if is_region_name(norm(city)) and "loc" not in res:       # для областей нужен ещё и населённый пункт
        return False
    if NEED_COORDS and res.get("lat") is None and not res.get("cv"):
        return False
    if res.get("d") or res.get("s"):
        # Старые записи районов без поля метро нужно один раз обновить.
        # "mv" ставится только после успешной проверки метро.
        return "m" in res and res.get("mv") == 2
    ttl = 24 * 3600 if res.get("p") else GEO_RETRY_SEC        # проверено не полностью — перепроверим через сутки
    return res.get("v", 0) >= GEO_VER and time.time() - res.get("t", 0) < ttl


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


def _geo_yandex_parse(payload):
    """Нормализует ответ Yandex Geocoder в список кандидатов район/координаты."""
    out = []
    members = (((payload or {}).get("response") or {}).get("GeoObjectCollection") or {}).get("featureMember") or []
    for member in members:
        obj = (member or {}).get("GeoObject") or {}
        meta = ((obj.get("metaDataProperty") or {}).get("GeocoderMetaData") or {})
        addr = meta.get("Address") or {}
        comps = addr.get("Components") or []
        district = locality = ""
        for comp in comps:
            kind, name = comp.get("kind"), (comp.get("name") or "").strip()
            if kind == "district" and name and not district:
                district = name
            elif kind == "locality" and name and not locality:
                locality = name
        pos = ((obj.get("Point") or {}).get("pos") or "").split()
        lon = lat = None
        if len(pos) >= 2:
            try: lon, lat = float(pos[0]), float(pos[1])
            except (TypeError, ValueError): pass
        out.append({"d": district, "s": "", "loc": locality,
                    "disp": addr.get("formatted") or obj.get("name") or "",
                    "lat": lat, "lon": lon})
    return out


def _geo_yandex_all(q, api_key):
    if not api_key:
        return []
    r = requests.get("https://geocode-maps.yandex.ru/v1/",
                     params={"apikey": api_key, "geocode": q, "lang": "ru_RU", "format": "json", "results": 5},
                     headers={"User-Agent": GEO_UA}, timeout=(8, 20))
    if r.status_code in (429,) or r.status_code >= 500:
        raise RuntimeError(f"Yandex HTTP {r.status_code}")
    if r.status_code >= 400:
        raise RuntimeError(f"Yandex HTTP {r.status_code}: {r.text[:180]}")
    return _geo_yandex_parse(r.json())


def _geo_yandex_reverse(lat, lon, api_key):
    if not api_key:
        return {}
    r = requests.get("https://geocode-maps.yandex.ru/v1/",
                     params={"apikey": api_key, "geocode": f"{lon},{lat}", "kind": "district",
                             "lang": "ru_RU", "format": "json", "results": 5},
                     headers={"User-Agent": GEO_UA}, timeout=(8, 20))
    if r.status_code == 429 or r.status_code >= 500:
        raise RuntimeError(f"Yandex reverse HTTP {r.status_code}")
    if r.status_code >= 400:
        raise RuntimeError(f"Yandex reverse HTTP {r.status_code}: {r.text[:180]}")
    vals = _geo_yandex_parse(r.json())
    return next((x for x in vals if x.get("d") or x.get("s")), vals[0] if vals else {})


def _geo_2gis_adm(item):
    """Выбирает городской район из adm_div 2ГИС, не подменяя его регионом/городом."""
    district = locality = ""
    for part in (item or {}).get("adm_div") or []:
        typ = norm(str(part.get("type") or part.get("kind") or ""))
        name = (part.get("name") or "").strip()
        if not name:
            continue
        if any(x in typ for x in ("район", "district")) and not district:
            district = name
        elif any(x in typ for x in ("город", "city", "насел")) and not locality:
            locality = name
    return district, locality


def _geo_2gis_all(q, api_key):
    if not api_key:
        return []
    r = requests.get("https://catalog.api.2gis.com/3.0/items/geocode",
                     params={"q": q, "fields": "items.point,items.geometry.centroid,items.adm_div,items.address,items.full_address_name",
                             "key": api_key}, headers={"User-Agent": GEO_UA}, timeout=(8, 20))
    if r.status_code == 429 or r.status_code >= 500:
        raise RuntimeError(f"2GIS HTTP {r.status_code}")
    if r.status_code >= 400:
        raise RuntimeError(f"2GIS HTTP {r.status_code}: {r.text[:180]}")
    out = []
    for item in ((r.json().get("result") or {}).get("items") or []):
        d, loc = _geo_2gis_adm(item)
        pt = item.get("point") or (item.get("geometry") or {}).get("centroid") or {}
        try:
            lat, lon = float(pt.get("lat")), float(pt.get("lon"))
        except (TypeError, ValueError, AttributeError):
            lat = lon = None
        out.append({"d": d, "s": "", "loc": loc,
                    "disp": item.get("full_address_name") or item.get("address_name") or item.get("name") or "",
                    "lat": lat, "lon": lon})
    return out


def _geo_2gis_reverse(lat, lon, api_key):
    if not api_key:
        return {}
    r = requests.get("https://catalog.api.2gis.com/3.0/items/geocode",
                     params={"lon": lon, "lat": lat,
                             "fields": "items.adm_div,items.address,items.full_address_name", "key": api_key},
                     headers={"User-Agent": GEO_UA}, timeout=(8, 20))
    if r.status_code == 429 or r.status_code >= 500:
        raise RuntimeError(f"2GIS reverse HTTP {r.status_code}")
    if r.status_code >= 400:
        raise RuntimeError(f"2GIS reverse HTTP {r.status_code}: {r.text[:180]}")
    items = (r.json().get("result") or {}).get("items") or []
    for item in items:
        d, loc = _geo_2gis_adm(item)
        if d or loc:
            return {"d": d, "s": "", "loc": loc}
    return {}



def _geo_overpass_point(lat, lon):
    """Бесплатный поиск административной области OSM, содержащей координату.
    Используется только после геокодирования; ответ не заменяет проверку города.
    """
    query = f"""[out:json][timeout:20];
is_in({float(lat)},{float(lon)})->.a;
area.a[boundary=administrative][name];
out tags;"""
    last_error = None
    for endpoint in ("https://overpass-api.de/api/interpreter",
                     "https://overpass.kumi.systems/api/interpreter"):
        try:
            r = requests.post(endpoint, data={"data": query},
                              headers={"User-Agent": GEO_UA}, timeout=(8, 25))
            if r.status_code == 429 or r.status_code >= 500:
                raise RuntimeError(f"HTTP {r.status_code}")
            r.raise_for_status()
            elements = (r.json() or {}).get("elements", [])
            names = []
            for el in elements:
                tags = el.get("tags") or {}
                name = (tags.get("name:ru") or tags.get("name") or "").strip()
                if not name:
                    continue
                admin = str(tags.get("admin_level") or "")
                # Уровни 8–10 обычно соответствуют городским районам/муниципальным частям.
                if admin in ("8", "9", "10") and re.search(r"(?i)район|округ", name):
                    names.append((admin, name))
            if names:
                names.sort(key=lambda x: (int(x[0]), len(x[1])))
                return {"d": names[0][1], "s": "", "loc": ""}
            return {}
        except Exception as exc:
            last_error = exc
    if last_error:
        raise last_error
    return {}


METRO_FILE = os.path.join(BASE, "sheets_search_metro_stations.json")
METRO_TTL = 30 * 24 * 3600
_metro = {"list": [], "t": 0, "fail": 0}


def _metro_download():
    """Все станции метро одним запросом: [[название, широта, долгота], ...]."""
    query = """[out:json][timeout:90];
(
  nwr[railway=station][station=subway](41,19,70,140);
  nwr[railway=station][subway=yes](41,19,70,140);
);
out center tags;"""
    last_error = None
    for endpoint in ("https://overpass-api.de/api/interpreter",
                     "https://overpass.kumi.systems/api/interpreter"):
        try:
            r = requests.post(endpoint, data={"data": query},
                              headers={"User-Agent": GEO_UA}, timeout=(8, 100))
            r.raise_for_status()
            data = r.json() or {}
            if data.get("remark"):          # сервер оборвал запрос: список неполный
                raise RuntimeError(data["remark"])
            res = []
            for el in data.get("elements", []):
                tags = el.get("tags") or {}
                name = (tags.get("name:ru") or tags.get("name") or "").strip()
                pos = el if "lat" in el else (el.get("center") or {})
                if name and "lat" in pos and "lon" in pos:
                    res.append([name, float(pos["lat"]), float(pos["lon"])])
            if not res:
                raise RuntimeError("пустой список станций")
            return res
        except Exception as exc:
            last_error = exc
    raise last_error


def _metro_stations():
    if _metro["list"] and time.time() - _metro["t"] < METRO_TTL:
        return _metro["list"]
    if not _metro["list"]:
        try:
            with open(METRO_FILE, encoding="utf-8") as f:
                d = json.load(f)
            _metro["list"], _metro["t"] = d["list"], d["t"]
            if time.time() - _metro["t"] < METRO_TTL:
                return _metro["list"]
        except (OSError, ValueError, KeyError):
            pass
    if time.time() - _metro["fail"] >= 300:           # после сбоя повтор не раньше чем через 5 минут
        try:
            _metro["list"], _metro["t"] = _metro_download(), time.time()
            log(f"[метро] загружен список станций: {len(_metro['list'])}")
            try:
                with open(METRO_FILE, "w", encoding="utf-8") as f:
                    json.dump({"t": _metro["t"], "list": _metro["list"]}, f, ensure_ascii=False)
            except OSError:
                log("[метро] не удалось сохранить список станций", exc=True)
        except Exception as exc:
            _metro["fail"] = time.time()
            log(f"[метро] список станций не загружен: {type(exc).__name__}: {exc}")
    if not _metro["list"]:
        raise RuntimeError("список станций метро пока недоступен")
    return _metro["list"]


def _geo_metro_nearby(lat, lon, radius=3000, limit=3):
    """Ближайшие станции метро из общего списка. Расстояние по прямой, не пеший маршрут."""
    p1, p2 = math.radians(float(lat)), math.radians(float(lon))
    found = {}
    for name, e_lat, e_lon in _metro_stations():
        q1, q2 = math.radians(e_lat), math.radians(e_lon)
        a = math.sin((q1-p1)/2)**2 + math.cos(p1)*math.cos(q1)*math.sin((q2-p2)/2)**2
        dist = int(round(6371000 * 2 * math.asin(min(1, math.sqrt(a)))))
        if dist <= radius and (name not in found or dist < found[name]["dist"]):
            found[name] = {"name": name, "dist": dist}
    return sorted(found.values(), key=lambda x: x["dist"])[:limit]


def geocode_district(address, city, yandex_key="", twogis_key=""):
    """Ищет район через OSM/Photon, затем Yandex и 2ГИС. None означает сетевой сбой."""
    city_n = norm(city or "")
    variants = _geo_variants(address, city)
    any_ok = False
    answered = set()
    partial = False
    hit = None

    def city_ok(c):
        disp = norm(c.get("disp") or "")
        if not city_n or not disp:
            return True
        # Проверяем и полное название населённого пункта, и короткие варианты.
        return city_n in disp or disp in city_n or city_n[:max(4, len(city_n)-2)] in disp

    def done(res, how):
        point = res if res.get("lat") is not None and res.get("lon") is not None else (hit or {})
        out = {"d": res.get("d", ""), "s": res.get("s", ""), "t": int(time.time()),
               "v": GEO_VER, "loc": res.get("loc") or (hit or {}).get("loc", ""), "src": how, "m": []}
        try:
            if point.get("lat") is not None and point.get("lon") is not None:
                out["lat"], out["lon"] = float(point["lat"]), float(point["lon"])
                out["m"] = _geo_metro_nearby(out["lat"], out["lon"])
            out["mv"] = 2
        except Exception as exc:
            log(f"[метро] «{address[:70]}»: {type(exc).__name__}: {exc}")
            out["m"] = []
        log(f"[районы] «{address[:70]}» -> {out.get('d')!r}/{out.get('s')!r} ({how})")
        return out

    # Только бесплатные открытые источники: Nominatim и Photon.
    providers = [("nominatim", _geo_nominatim_all), ("photon", _geo_photon_all)]

    for name, fn in providers:
        for q in variants:
            try:
                cands = fn(q)
                any_ok = True
                answered.add(name)
            except Exception as e:
                log(f"[районы] {name} «{q}»: {type(e).__name__}: {e}")
                partial = True
                continue
            cands = [c for c in cands if city_ok(c)]
            for c in cands:
                if c.get("d") or c.get("s"):
                    return done(c, f"{name}: {q}")
            if cands and hit is None:
                hit = next((c for c in cands if c.get("lat") is not None and c.get("lon") is not None), None)
                if hit is None:
                    hit = cands[0]

    # Если адрес найден, но прямой ответ не содержит район, ищем район по координатам.
    if hit and hit.get("lat") is not None and hit.get("lon") is not None:
        reverses = [("nominatim", lambda: _geo_nominatim_reverse(hit["lat"], hit["lon"], z)) for z in (16, 14, 12)]
        reverses.append(("photon", lambda: _geo_photon_reverse(hit["lat"], hit["lon"])))
        reverses.append(("overpass", lambda: _geo_overpass_point(hit["lat"], hit["lon"])))
        for name, fn in reverses:
            try:
                rv = fn()
                any_ok = True
                answered.add(name)
                if rv.get("d") or rv.get("s"):
                    return done(rv, f"{name} reverse")
            except Exception as e:
                partial = True
                log(f"[районы] {name} reverse: {type(e).__name__}: {e}")

    if not any_ok:
        return None
    log(f"[районы] «{address[:70]}»: район не найден (провайдеры: {', '.join(answered)})")
    res = {"d": "", "s": "", "t": int(time.time()), "v": GEO_VER,
           "loc": (hit or {}).get("loc", "")}
    if hit and hit.get("lat") is not None and hit.get("lon") is not None:
        try:
            res["lat"], res["lon"] = float(hit["lat"]), float(hit["lon"])
            res["m"] = _geo_metro_nearby(res["lat"], res["lon"])
            res["mv"] = 2
        except Exception as exc:
            log(f"[метро] «{address[:70]}»: {type(exc).__name__}: {exc}")
            res["m"] = []
    # Неудачу считаем предварительной: хотя бы один дополнительный источник не ответил.
    if partial or len(answered) < 3:
        res["p"] = 1
    return res


MANUAL_DISTRICTS_FILE = os.path.join(APP_DIR, "districts_manual.txt")
MANUAL_TEMPLATE = """# Ручные районы. Одна строка = одно правило:   Город ; часть адреса ; Район
# Часть адреса можно не писать — тогда район ставится всем адресам города:   Майкоп ; ; Центральный
# Строки с # игнорируются. Пример:
# Смоленск ; 25 Сентября ул., 35а ; Заднепровский
"""
_MANUAL_CACHE = [None, []]
# районы, которых не находят карты; districts_manual.txt важнее этого списка
BUILTIN_DISTRICTS = [
    ('Санкт-Петербург', 'Уральская ул., 4', 'Василеостровский район'),
    ('Санкт-Петербург', 'Морская наб., 15', 'Василеостровский район'),
    ('Санкт-Петербург', 'Большой Сампсониевский проспект, 66', 'Выборгский район'),
    ('Санкт-Петербург', 'Лыжный пер., 1', 'Приморский район'),
    ('Ленинградская область', 'поселок Ленинское', 'Выборгский район'),
    ('Самара', 'проезд 4-й, дом 66', 'Октябрьский район'),
    ('Санкт-Петербург', 'Колпино', 'Колпинский район'),
    ('Санкт-Петербург', 'Шушары', 'Пушкинский район'),
    ('Санкт-Петербург', 'Парголово', 'Выборгский район'),
    ('Санкт-Петербург', 'Малое Карлино', 'Ломоносовский район'),
    ('Ленинградская область', 'Тельман', 'Тосненский район'),
    ('Ленинградская область', 'Усть-Луга', 'Кингисеппский район'),
    ('Самара', 'Лопатино', 'Волжский район'),
    ('Воронеж', 'Ямное', 'Рамонский район'),
    ('Московская область', 'Отрадное', 'городской округ Красногорск'),
    ('Московская область', 'Наро-Фоминск', 'Наро-Фоминский городской округ'),
    ('Московская область', 'Малоярославец', 'Малоярославецкий район'),
    ('Тверь', 'Черногубов', 'Калининский район'),
]


def manual_rules():
    built = [(norm(c), fold_homoglyphs(norm(a)), d) for c, a, d in BUILTIN_DISTRICTS]
    return _file_rules() + built


def _file_rules():
    try:
        mt = os.path.getmtime(MANUAL_DISTRICTS_FILE)
    except OSError:
        return []
    if _MANUAL_CACHE[0] != mt:
        rules = []
        try:
            with open(MANUAL_DISTRICTS_FILE, encoding="utf-8-sig") as f:
                for line in f:
                    line = line.strip()
                    if not line or line.startswith("#"):
                        continue
                    parts = [x.strip() for x in line.split(";")]
                    if len(parts) >= 3 and parts[0] and parts[2]:
                        rules.append((norm(parts[0]), fold_homoglyphs(norm(parts[1])), parts[2]))
        except OSError:
            pass
        _MANUAL_CACHE[0], _MANUAL_CACHE[1] = mt, rules
    return _MANUAL_CACHE[1]


def apply_manual_districts(items):
    """Ручные районы из districts_manual.txt важнее данных карт. items: [(ключ, адрес, город)]."""
    rules = manual_rules()
    if not rules:
        return 0
    n = 0
    for key, addr, city in items:
        city_n, addr_n = norm(city or ""), fold_homoglyphs(norm(addr or ""))
        for rc, ra, district in rules:
            if rc == city_n and (not ra or ra in addr_n):
                cur = _DISTRICTS.get(key)
                if not isinstance(cur, dict):
                    cur = {}
                if not (cur.get("loc") == "вручную" and cur.get("d") == district
                        and isinstance(cur.get("m"), list)):
                    new = dict(cur, d=district, s="", t=int(time.time()), v=GEO_VER, loc="вручную")
                    if not isinstance(new.get("m"), list):
                        new["m"] = []
                        new.pop("mv", None)
                    _DISTRICTS[key] = new
                    n += 1
                break
    return n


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


def metro_display(res):
    """Короткий список ближайших станций; расстояние по прямой, в километрах."""
    stations = (res or {}).get("m") or []
    parts = []
    for item in stations[:3]:
        if not isinstance(item, dict) or not item.get("name"):
            continue
        try:
            dist = int(item.get("dist", 0))
        except (TypeError, ValueError):
            dist = 0
        suffix = f" {max(dist / 1000, 0.1):.1f} км".replace(".", ",") if dist > 0 else ""
        parts.append(str(item["name"]).strip() + suffix)
    return ", ".join(parts)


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
_REGION_WORD = re.compile(r"(?i)област|(?<!\w)обл\.|край(?!\w)|республика(?!\w)|(?<!\w)респ\.|округ|"
                          r"(?<!\w)(?:рф|россия)(?!\w)|^\s*\d{6}\s*$")


def street_query(addr):
    """«г. Краснодар, ул. Восточный обход, 19» -> «Восточный обход»; «Доваторцев ул., 75А» -> «Доваторцев».
    Город, область, индекс и номер дома пропускаем — нужна именно улица."""
    parts = [re.sub(r"^\d{6}\s+", "", p.strip()) for p in (addr or "").split(",") if p.strip()]
    street_words = _ADDR_TYPE_WORDS - _NOT_STREET_WORDS

    def is_city(p):
        return bool(re.match(r"(?i)\s*(?:г\.\s*|г\s+|город\s+|гор\.\s*)\S", p))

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

    if rec.get("gid") in (541221892, 1786913934) or "онлайн" in sheet:
        tip = by(2)
        return {
            "тк": tk_num(),
            "дивизион": (by(hdr_idx("дивизион")) if hdr_idx("дивизион") is not None else
                         by(5) if len(hdr_n) > 5 and hdr_n[4].startswith("город") and hdr_n[5].startswith("город") else ""),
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
        chts, comm = by(9), by(14 if hdr_idx("комментар") is None else hdr_idx("комментар"))
        # ЧТС пуст и в комментарии нет ни уровня, ни ставки — берём из «Периода действия»
        if not parse_chts_level(chts) and not comment_levels(comm) and not comment_rate_items(comm):
            lv = period_level(by(10))
            if lv:
                chts = f"{lv}{' ур' if lv <= 5 else ''} (из «Периода действия»)"
        return {
            "тк": tk_num(),
            "дивизион": division(),
            "адрес": by(1),
            "город": by(2),
            "должность": by(5),
            "чтс": chts,
            "чтс_num": parse_chts_level(chts),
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


_TOWN_RE = re.compile(r"(?:^|,)\s*(?i:г\.о\.|г\.|г |город |пгт\.?|р\.п\.|с\.п\.|пос\.|пос[её]лок |село |с\.|п\.|станица )\s*"
                      r"([А-ЯЁ][а-яё]+(?:-[А-Яа-яЁё]+)*(?: [А-ЯЁ][а-яё]+)?)")


def other_town(addr, city):
    """Город из адреса («г. Березники»), если он не тот, что в колонке «Город» («Пермь»)."""
    m = _TOWN_RE.search(addr or "")
    a, b = norm(m.group(1) if m else ""), norm(city or "")
    if not a or not b or is_region_name(b):
        return ""
    names = [b] + [norm(x) for x in CITY_ALIASES.get(b, [])]
    return "" if any(a.startswith(x) or x.startswith(a) for x in names) else m.group(1)


# График «узнаете на собеседовании», а сам он написан в комментарии — берём из комментария
_VAGUE_GRAPH = re.compile(r"собесед|обсужда|уточн", re.I)
_GRAPH_BITS = re.compile(
    r"(?<![\d./:])[1-7]/[1-7](?![\d/]|[.:]\d|\s*(?:год|лет|ставк))"
    r"|(?:(?<![а-я])с\s*)?(?<![\d.])\d{1,2}[:.]\d\d\s*(?:-|–|—|до)\s*\d{1,2}[:.]\d\d"
    r"|(?<![а-я])с\s*\d{1,2}(?:\s*ч\.?)?\s*до\s*\d{1,2}(?![\d./])(?:\s*ч(?:ас\w*)?(?![а-я]))?"
    r"|(?<![\d./])\d{1,2}\s*-\s*\d{1,2}\s*ч(?:ас\w*)?(?![а-я])"
    r"|по\s*\d{1,2}\s*час\w*|гибк\w+(?:\s+график)?|скользящ\w+(?:\s+график)?"
    r"|(?<![а-я])в (?:день|ночь)(?![а-я])", re.I)


def graph_from_comment(graph, comment):
    if graph and not _VAGUE_GRAPH.search(graph):
        rx = r"(?<![\d./:])[1-7]/[1-7](?![\d/]|[.:]\d|\s*(?:год|лет|ставк))"
        have = re.findall(rx, graph)
        extra = [x for x in dict.fromkeys(re.findall(rx, comment or "")) if x not in have]
        return f"{graph}; также {', '.join(extra)}" if have and extra else graph
    def bits_of(text):
        found = {}
        for m in _GRAPH_BITS.finditer(text):
            found.setdefault(m.group(0).lower(), m.group(0))
        return ", ".join(found.values())

    # «1. Бакалея: … 2. СОФ: …» — график отдельно по каждой секции
    parts = re.split(r"(?:^|\s)\d\.\s+(?=[А-ЯЁ])", comment or "")
    sections = [f"{head.strip()}: {bits_of(rest)}" for head, sep, rest in (p.partition(":") for p in parts)
                if sep and len(head) <= 25 and bits_of(rest)]
    return "; ".join(sections) if len(sections) > 1 else bits_of(comment or "") or graph


# Фильтр «График»: ищем в поле графика и в комментарии
SCHED_CHOICES = {"2/2": r"(?<![\d/.])2/2(?![\d/])", "3/3": r"(?<![\d/.])3/3(?![\d/])",
                 "4/2": r"(?<![\d/.])4/2(?![\d/])", "4/3": r"(?<![\d/.])4/3(?![\d/])",
                 "5/2": r"(?<![\d/.])5/2(?![\d/])", "6/1": r"(?<![\d/.])6/1(?![\d/])",
                 "гибкий": r"гибк", "в день": r"(?<![а-я])(?:день|дневн)", "в ночь": r"(?<![а-я])(?:ночь|ночн)"}


def sched_match(choice, k):
    text = norm(f"{k.get('график', '')} {k.get('комментарий', '')}")
    return re.search(SCHED_CHOICES.get(choice, re.escape(choice)), text) is not None


def _ev_entry(rec):
    """(rec, поля вакансии, нормализованные поля) — считается один раз на строку базы.
    Поиск по тысячам строк раньше заново разбирал каждую строку при каждом нажатии клавиши."""
    ent = _EV_CACHE.get(id(rec))
    if ent is None or ent[0] is not rec:
        k = _extract_vacancy_raw(rec)
        if rec.get("book") != "Дом Лента":
            k["график"] = graph_from_comment(k.get("график", ""), k.get("комментарий", ""))
        k["др_город"] = other_town(k.get("адрес", ""), k.get("город", ""))
        if k["др_город"]:
            k["нп"] = f"⚠ {k['др_город']}, а не {k.get('город', '')}!"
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


def period_level(text):
    """Уровень из колонки «Период действия уровня ЧТС»: «с/з-7», «4 ур по новым правилам»; даты не в счёт."""
    m = re.search(r"(?<![а-яёa-z])[сc]\s*/\s*з\s*[-–—]?\s*(1[0-5]|[1-9])(?![\d.,/])", text or "", re.I)
    if m:
        return int(m.group(1))
    lv = comment_levels(text or "")
    return lv[0] if lv else 0


def limit_picker_age(rec, key):
    """Лента Онлайн: пикеров (сборщиков заказов) набирают только до 45 лет."""
    job = norm(key.get("должность", ""))
    if "онлайн" not in norm(rec.get("sheet", "")) or not ("пикер" in job or "сборщик" in job):
        return
    age = (key.get("возраст") or "").strip()
    nums = [int(n) for n in re.findall(r"\d{1,2}", age)]
    if len(nums) > 1 and nums[-1] <= 45:      # «18 - 40» в таблице строже — не трогаем
        return
    key["возраст"] = f"{age}, до 45 лет" if nums else "до 45 лет"


def work_requirements(text):
    """Медкнижка и самозанятость из комментария."""
    t = re.sub(r"\s+", " ", (text or "").lower().replace("ё", "е"))
    out = []
    if re.search(r"(?:лмк|мед[а-я]*[ .]{0,3}(?:кн(?:иж|ик|иг|ж)|кнш|кних|кн(?![а-я]))[а-я]*|сан[а-я]*[ .]{0,2}книж[а-я]*|(?<![а-я])м/к(?![а-я])|(?<![а-я-])мк(?![а-я]))", t):
        if re.search(r"с (?:1|первого)(?:-?го)? (?:дня|смены)|(?:лмк|мед[а-я]*[ .]{0,3}(?:кн(?:иж|ик|иг|ж)|кнш|кних|кн(?![а-я]))[а-я]*|сан[а-я]*[ .]{0,2}книж[а-я]*|(?<![а-я])м/к(?![а-я])|(?<![а-я-])мк(?![а-я])) сразу", t):
            out.append("ЛМК с первого дня")
        elif re.search(r"(?:без|бе3) (?:лмк|мк(?![а-я])|мед[а-я]*[ .]{0,3}(?:кн(?:иж|ик|иг|ж)|кнш|кних|кн(?![а-я])))(?![^.;]{0,30}не (?:направ|приглаш|присыл|рассматр|бер))|(?:лмк|мед[а-я]*[ .]{0,3}(?:кн(?:иж|ик|иг|ж)|кнш|кних|кн(?![а-я]))[а-я]*|сан[а-я]*[ .]{0,2}книж[а-я]*|(?<![а-я])м/к(?![а-я])|(?<![а-я-])мк(?![а-я]))[ (]{0,3}(?:при наличии|желательн|не обязат|через \d)|(?:лмк|мед[а-я]*[ .]{0,3}(?:кн(?:иж|ик|иг|ж)|кнш|кних|кн(?![а-я]))[а-я]*|сан[а-я]*[ .]{0,2}книж[а-я]*|(?<![а-я])м/к(?![а-я])|(?<![а-я-])мк(?![а-я])) [а-я ]{0,10}через \d", t):
            out.append("ЛМК: можно начать без неё, см. комментарий")
        else:
            out.append("нужна ЛМК")
    elif re.search(r"мед[а-я]*[. ]{0,2}(?:осмотр|комисс)", t):
        out.append("нужен медосмотр")
    if re.search(r"только (?:через |со статусом |с )?(?:смз|самозан)|только самозанят|(?:самозанятость|самозанятости|смз) обязательн|обязательн[а-я]* (?:оформление )?(?:смз|самозанят)|по гпх не присылать", t):
        out.append("только самозанятые (СМЗ)")
    elif re.search(r"(?<![а-я])смз(?![а-я])|самозан|самозн", t):
        out.append("СМЗ, см. комментарий")
    return out


# Точки карты Купер во вкладке «Купер»: названия значков и цветов
_PIN_SHAPES = {"1603": "домики", "1526": "книги", "1899": "метки", "1751": "инопланетяне",
               "1538": "машины", "1502": "звёзды"}
_PIN_COLORS = {"0288d1": "синие", "3949ab": "тёмно-синие", "0097a7": "бирюзовые", "0f9d58": "зелёные",
               "a52714": "красные", "f57c00": "оранжевые", "e65100": "тёмно-оранжевые",
               "c2185b": "розовые", "9c27b0": "фиолетовые"}


# цвета подписей в списке (чуть светлее, чем на карте, чтобы читались на тёмном фоне)
_PIN_TEXT = {"0288d1": "#29a3e8", "3949ab": "#7986cb", "0097a7": "#26c6da", "0f9d58": "#2fbf71",
             "a52714": "#e06055", "f57c00": "#ff9a2e", "e65100": "#ff7a33", "c2185b": "#ec5f94",
             "9c27b0": "#c062d4"}


# Ссылки в «Купере» не показываем и не копируем: за них могут заблокировать на Авито
_LINK_RX = re.compile(r"(?:https?://|www\.)\S+|\b[\w-]+(?:\.[\w-]+)*\.(?:ru|com|me|cc|gl|su|рф)(?:/\S*)?(?![\w@])", re.I)
_LINK_LABEL_RX = re.compile(r"(?:яндекс[ .]*карт[ыа]?|2 ?[гg][ии]?[сs]|google[ .]*(?:maps|карты)?|гугл[ .]*карты|ссылка[^:]{0,30}|карт[ыа])\s*[:\-—–]*", re.I)


def no_links(text):
    lines = (_LINK_RX.sub("", x).strip() for x in (text or "").split("\n"))
    return "\n".join(x for x in lines if x and not _LINK_LABEL_RX.fullmatch(x))


# Телефоны и ссылки в копируемое не попадают: за них на Авито блокируют
_BAN_RX = re.compile(r"(?:https?://|www\.)\S+|(?<![\w@.])(?:[\w-]+\.)?(?:avito\.ru|yandex\.ru|2gis\.\w+|clck\.ru)\S*"
                     r"|(?<![\d])(?:\+7|[78])[ \t(-]*\d{3}[ \t)-]*\d{3}[ \t-]*\d{2}[ \t-]*\d{2}(?!\d)", re.I)


def no_contacts(text):
    return _BAN_RX.sub("", str(text))


def cooper_points_find(points, words):
    """Точки по городу из поиска: город в названии целым словом («Казань», но не «Казанская»).
    Если целиком не нашлось — по любой части названия и описания."""
    if not words:
        return list(points)
    rxs = [re.compile(r"(?<![а-я-])" + re.escape(w) + r"(?![а-я-])") for w in words]
    head = lambda p: norm((p["name"] or "").strip().split("\n")[0])
    found = [p for p in points if all(r.search(head(p)) for r in rxs)]
    return found or [p for p in points if all(w in norm(p["name"] + " " + p["desc"]) for w in words)]


def cooper_pin_label(p):
    color = (p.get("color") or "").lstrip("#").lower()
    icon = p.get("icon") or "1899"
    return f"{_PIN_COLORS.get(color, '')} {_PIN_SHAPES.get(icon, 'значок ' + icon)}".strip()


def cooper_points_summary(found):
    counts = {}
    for p in found:
        color = (p.get("color") or "").lstrip("#").lower()
        icon = p.get("icon") or "1899"
        label = f"{_PIN_COLORS.get(color, '')} {_PIN_SHAPES.get(icon, 'значок ' + icon)}".strip()
        counts[label] = counts.get(label, 0) + 1
    return "\n".join(f"• {k}: {n}" for k, n in sorted(counts.items(), key=lambda x: -x[1]))


# Как должность называется в объявлении (меняется в настройках)
AD_NAMES_OLD = "Табакошоп универсал = продавец-кассир\nЗоомаркет универсал = продавец-кассир"
# в кавычках — только должность целиком (услуга «Универсальная…» не в счёт)
AD_NAMES_DEFAULT = AD_NAMES_OLD + '\n"универсал" = работник торгового зала'


def ad_title(rules, k):
    """Правило «слова из должности или услуги = название в объявлении», по строке на правило."""
    words_of = lambda t: norm(re.sub(r"[_-]+", " ", t or "")).split()
    for line in (rules or "").split("\n"):
        left, sep, name = line.partition("=")
        exact = left.strip().startswith('"') and left.strip().endswith('"')
        need = words_of(left.strip().strip('"'))
        if not (sep and need and name.strip()):
            continue
        if exact:
            if words_of(k.get("должность", "")) == need:
                return name.strip()
            continue
        for field in ("должность", "услуга"):
            have = words_of(k.get(field, ""))
            if all(any(h.startswith(w) for h in have) for w in need):
                return name.strip()
    return ""


# Обязанности кратко (по hrprofimonsters.ru/lentaoffline); порядок важен
DUTIES = [
    ("помощник пекар", "• Подготовка ингредиентов\n• Поддержка процесса приготовления теста\n• Поддержка при выпечке\n• Помощь в упаковке и оформлении\n• Уборка и поддержание порядка\n• Соблюдение санитарных норм\n• Обслуживание оборудования"),
    ("помощник повар", "• Подготовка ингредиентов\n• Помощь в приготовлении блюд\n• Поддержание чистоты и порядка\n• Подготовка кухонного оборудования\n• Помощь в организации процесса\n• Соблюдение правил безопасности"),
    ("пекар", "• Приготовление теста\n• Формование и выпечка\n• Украшение и декорирование\n• Контроль качества\n• Соблюдение санитарных норм\n• Уборка и поддержание порядка"),
    ("повар", "• Приготовление блюд\n• Обеспечение качества продуктов\n• Соблюдение стандартов сервиса\n• Работа с оборудованием\n• Контроль за запасами и инвентарем\n• Соблюдение стандартов безопасности"),
    ("прилавок", "• Обслуживание покупателей\n• Размещение товаров за прилавком\n• Контроль за сроками годности\n• Участие в акциях и распродажах\n• Обеспечение высокого уровня сервиса\n• Соблюдение правил безопасности"),
    ("сервисн", "• Обслуживание покупателей\n• Размещение товаров на полках\n• Контроль за сроками годности\n• Работа за прилавком\n• Обеспечение высокого уровня сервиса\n• Соблюдение правил безопасности"),
    ("табакошоп", "• Обслуживание покупателей\n• Работа с кассой\n• Размещение товаров на полках\n• Контроль за сроками годности\n• Участие в акциях и распродажах\n• Обеспечение высокого уровня сервиса\n• Соблюдение правил безопасности"),
    ("зоомаркет", "• Обслуживание покупателей\n• Работа с кассой\n• Размещение товаров на полках\n• Контроль за сроками годности\n• Участие в акциях и распродажах\n• Обеспечение высокого уровня сервиса\n• Соблюдение правил безопасности"),
    ("продавец универсал", "• Обслуживание покупателей\n• Работа с кассой\n• Размещение товаров на полках\n• Контроль за сроками годности\n• Участие в акциях и распродажах\n• Обеспечение высокого уровня сервиса\n• Соблюдение правил безопасности"),
    ("универсал", "• Размещение товаров согласно планограмме\n• Поддержание порядка и чистоты\n• Контроль за сроками годности\n• Обслуживание покупателей\n• Проведение акций и рекламных мероприятий\n• Соблюдение правил безопасности"),
    ("ртз", "• Размещение товаров согласно планограмме\n• Поддержание порядка и чистоты\n• Контроль за сроками годности\n• Обслуживание покупателей\n• Проведение акций и рекламных мероприятий\n• Соблюдение правил безопасности"),
    ("работник торгов", "• Размещение товаров согласно планограмме\n• Поддержание порядка и чистоты\n• Контроль за сроками годности\n• Обслуживание покупателей\n• Проведение акций и рекламных мероприятий\n• Соблюдение правил безопасности"),
    ("продавец", "• Обслуживание покупателей\n• Размещение товаров на полках\n• Контроль за сроками годности\n• Участие в акциях и распродажах\n• Обеспечение высокого уровня сервиса\n• Соблюдение правил безопасности"),
    ("кассир", "• Обслуживание покупателей\n• Управление финансами\n• Проведение операций с платежными средствами\n• Обработка возвратов и обменов\n• Контроль за работой кассового оборудования\n• Обеспечение высокого уровня сервиса"),
    ("грузчик", "• Разгрузка товаров\n• Погрузка товаров\n• Перемещение товаров\n• Подготовка товаров к реализации\n• Соблюдение правил безопасности\n• Сотрудничество с другими отделами"),
    ("дворник", "• Уборка территории\n• Уборка мусора\n• Обеспечение безопасности\n• Сезонные работы\n• Сотрудничество с другими службами"),
    ("мойщик", "• Мытье посуды и утвари\n• Уборка и чистка рабочих поверхностей\n• Уход за уборочным оборудованием\n• Вынос мусора\n• Соблюдение стандартов безопасности\n• Сотрудничество с другими отделами"),
    ("опрр", "• Прием и разгрузка товаров\n• Распределение товаров по складу\n• Подготовка товаров к выкладке\n• Обслуживание и уход за оборудованием\n• Соблюдение правил и стандартов безопасности\n• Сотрудничество с другими отделами"),
    ("разнорабоч", "• Уборка и поддержание порядка\n• Помощь в разгрузке и размещении товаров\n• Поддержка складских операций\n• Помощь с переноской и уборкой\n• Поддержка других отделов"),
    ("подсобн", "• Уборка и поддержание порядка\n• Помощь в разгрузке и размещении товаров\n• Поддержка складских операций\n• Помощь с переноской и уборкой\n• Поддержка других отделов"),
    ("прессовщик", "• Сбор и сортировка отходов\n• Прессование материалов\n• Поддержание чистоты\n• Обслуживание оборудования"),
    ("уборщи", "• Уборка торгового зала\n• Чистка санитарных помещений\n• Уборка складских и производственных помещений\n• Утилизация мусора\n• Соблюдение стандартов безопасности"),
    ("фасовщик", "• Фасовка товаров\n• Контроль качества\n• Соблюдение правил упаковки\n• Подготовка товаров к продаже\n• Уборка и поддержание порядка\n• Соблюдение стандартов безопасности")]


# Онлайн (hrprofimonsters.ru/lentaonline): «Универсал» тут другой
DUTIES_ONLINE = [
    ("вело", "• Получение и подготовка к заказам\n• Доставка товаров\n• Взаимодействие с клиентами\n• Обязательная коммуникация с сотрудниками Ленты в мессенджерах\n• Соблюдение правил дорожного движения\n• Уход за велосипедом"),
    ("кгт", "• Получение и подготовка к заказам\n• Доставка товаров\n• Взаимодействие с клиентами\n• Обязательная коммуникация с сотрудниками Ленты в мессенджерах\n• Соблюдение правил дорожного движения\n• Нужно вместительное авто"),
    ("авто", "• Получение заказов\n• Подготовка к доставке\n• Доставка товаров\n• Взаимодействие с клиентами\n• Обязательная коммуникация с сотрудниками Ленты в мессенджерах\n• Соблюдение правил и стандартов безопасности"),
    ("универсал", "• Сборка заказов\n• Доставка клиентам\n• Работа по графику"),
    ("пикер", "• Получение заказов\n• Сбор товаров\n• Проверка товаров\n• Упаковка товаров\n• Подготовка к выдаче\n• Взаимодействие с клиентами\n• Обязательная коммуникация с сотрудниками Ленты в мессенджерах"),
    ("сборщик", "• Получение заказов\n• Сбор товаров\n• Проверка товаров\n• Упаковка товаров\n• Подготовка к выдаче\n• Взаимодействие с клиентами\n• Обязательная коммуникация с сотрудниками Ленты в мессенджерах"),
    ("рдс", "• Выдача товаров Ozon\n• Контроль сроков годности\n• Соблюдение ротации\n• Поиск товара на складах\n• Отслеживание пополнения")]


def duties(job, table=DUTIES):
    have = norm(re.sub(r"[_-]+", " ", job or "")).split()
    return next((text for key, text in table
                 if all(any(h.startswith(w) for h in have) for w in key.split())), "")


# Купер, кратко (hrprofimonsters.ru/kuper)
def cooper_duties(role):
    role = norm(role or "")
    if "сборщик" in role:
        return ("Сбор заказов по приложению", "Оплата на кассе корпоративной картой",
                "Упаковка и передача курьеру", "Звонки клиентам для уточнения")
    if "курьер" in role:
        return ("Приём заказов в приложении", "Доставка по ближайшим районам",
                "Нужен телефон на Android или iOS")
    return ()


def vacancy_warnings(k):
    """Важные ограничения вакансии из возраста, комментария и доп. информации."""
    t = norm(f"{k.get('комментарий', '')} | {k.get('доп_инфо', '')}")
    out = []
    age = norm(k.get("возраст", ""))
    m = re.search(r"до\s*(\d{2})\s*(?:лет|года|$)", age) or re.search(r"\d{2}\s*[-–]\s*(\d{2})", age)
    m = m or re.search(r"(?<![а-я])до\s*(\d{2})\s*лет", t)
    if m:
        out.append(f"возраст до {m.group(1)} лет")
    no_exp = re.sub(r"без опыта|опыт[а-я ]{0,20}не (?:требу|обязател|нуж)[а-я]*"
                    r"|опыт[а-я ]{0,20}(?:желател|приветств)[а-я]*"
                    r"|(?:желательно|можно) (?:и )?с опытом", " ", t)
    if not re.search(r"без опыта(?! не)", t) and re.search(r"(?<![а-я])с опытом|опыт[а-я ]{0,25}(?:обязател|требуется|необходим)"
                 r"|(?:нужен|обязателен|требуется) опыт", no_exp):
        out.append("нужен опыт")
    # «мужчина или женщина» и «желательно мужчина» — не ограничение
    t = re.sub(r"мужчин[а-я]*\s*(?:,|/|или|и)\s*женщин[а-я]*|женщин[а-я]*\s*(?:,|/|или|и)\s*мужчин[а-я]*"
               r"|желательно\s*[-–:]?\s*(?:мужчин|женщин)[а-я]*", " ", t)
    man = re.search(r"только мужчин|\(\s*мужчин|-\s*мужчин|нужен мужчина|нужны мужчины", t)
    woman = re.search(r"только женщин|\(\s*женщин|-\s*женщин|нужна женщина|нужны женщины", t)
    if man and woman:
        out.append("есть требования по полу, см. комментарий")
    elif man:
        out.append("мужчины (см. комментарий)")
    elif woman:
        out.append("женщины (см. комментарий)")
    return out + work_requirements(" | ".join(str(k.get(x) or "") for x in ("комментарий", "график")))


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
    if rec.get("gid") in (1579328467, 1016714311) or "оффлайн" in sheet:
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
        # плавно: запоминаем, куда ехать, и подъезжаем небольшими шагами
        box = self.canvas.bbox("all")
        if not box or box[3] <= self.canvas.winfo_height():
            return
        total = float(box[3])
        running = getattr(self, "_goal", None) is not None
        start = self._goal if running else self.canvas.yview()[0] * total
        self._goal = max(0.0, min(total - self.canvas.winfo_height(), start - e.delta / 120 * 36))
        if not running:
            self._glide(total)

    def _glide(self, total):
        now = self.canvas.yview()[0] * total
        step = (self._goal - now) * .35
        if abs(self._goal - now) < 3:
            self.canvas.yview_moveto(self._goal / total)
            self._goal = None
            return
        self.canvas.yview_moveto((now + step) / total)
        self.after(16, self._glide, total)


def smooth_tree_wheel(root):
    """В таблицах tkinter прокрутка только по строкам: проходим их по одной, а не рывком по три."""
    left = {}

    def step(tree):
        n = left.get(tree, 0)
        if not n or not tree.winfo_exists():
            left.pop(tree, None)
            return
        way = 1 if n > 0 else -1
        tree.yview_scroll(way, "units")
        left[tree] = n - way
        root.after(22, step, tree)

    def wheel(e):
        tree = e.widget
        running = tree in left
        left[tree] = max(-12, min(12, left.get(tree, 0) - int(e.delta / 120)))
        if not running:
            step(tree)
        return "break"

    root.bind_class("Treeview", "<MouseWheel>", wheel)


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
        self.copy_route = tk.BooleanVar(value=False)         # маршрут в тексте точки Купера
        self.show_inactive = tk.BooleanVar(value=True)      # неактуальные вакансии серым в конце списка
        self.dense = tk.BooleanVar(value=False)              # плотный режим интерфейса
        self.inactive_color = tk.StringVar(value="")         # свой цвет неактуальных строк (пусто — серый по теме)
        self.topmost = tk.BooleanVar(value=False)
        self.theme_name = "Тёмная"
        # спец.фильтр: True — считать по спец-тарифу (ставка от администратора),
        # False — по обычной ставке из таблицы
        self.use_special = tk.BooleanVar(value=False)
        self.svc_filter_on = tk.BooleanVar(value=False)   # показывать фильтр «Услуга» в поиске
        self.warn_on = tk.BooleanVar(value=True)          # строка «Важно» в подробной информации
        self.rates_on = tk.BooleanVar(value=True)          # блок «Ставки по городу»
        self.ad_names = tk.StringVar(value=AD_NAMES_DEFAULT)   # «должность = название в объявлении»
        self.show_near = tk.BooleanVar(value=False)        # расстояния до других адресов
        self.near_count = tk.StringVar(value="5")          # сколько соседних адресов показывать
        self.sched_filter_on = tk.BooleanVar(value=False)  # фильтр «График» в поиске
        self.metro_filter_on = tk.BooleanVar(value=False)  # фильтр «Метро» в поиске
        self.f_metro = tk.StringVar()
        self.f_sched = tk.StringVar()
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
        self.yandex_geo_key = tk.StringVar(value="")
        self.twogis_geo_key = tk.StringVar(value="")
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
        self.layout_mode = tk.StringVar(value="Автоматически")  # Авто / Ноутбук / Монитор
        self._load_config()
        # Поток геокодирования читает обычные строки, а не Tk StringVar (Tkinter не thread-safe).
        self._geo_api_keys = (self.yandex_geo_key.get().strip(), self.twogis_geo_key.get().strip())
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
        # Выбор компоновки: автоматический, ноутбук (разделённый) или монитор (старый).
        _auto_laptop = root.winfo_screenheight() < 850 and root.winfo_screenwidth() >= 1200
        self._wide = (self.layout_mode.get() == "Ноутбук" or
                      (self.layout_mode.get() == "Автоматически" and _auto_laptop))
        UI["dense"] = bool(self.dense.get()) or self._wide

        root.title(APP_NAME)
        _w, _h = preset_size(root, self.win_preset.get())
        root.geometry(self._initial_geometry(_w, _h))
        self.theme_var = tk.StringVar(value=self.theme_name)
        self.t = apply_theme(root, self.theme_var.get())
        root.attributes("-topmost", self.topmost.get())
        root.columnconfigure(0, weight=1)

        # ----- верхняя панель (компактная) -----
        root.minsize(min(520, max(420, root.winfo_screenwidth() - 30)),
                     min(600, max(420, root.winfo_screenheight() - 120)))
        root.columnconfigure(0, weight=1)
        root.rowconfigure(2, weight=1)      # вся высота — у блока со списками

        top = ttk.Frame(root, padding=(8, 6, 8, 0))
        top.grid(row=0, column=0, sticky="ew")
        top.columnconfigure(0, weight=1)

        # шапка: название + кнопки
        brand = ttk.Frame(top)
        brand.grid(row=0, column=0, sticky="ew")
        # шапка: круглый значок и название, под ними разделы
        badge = tk.Canvas(brand, width=40, height=40, highlightthickness=0, bd=0)

        def draw_badge(_e=None):
            st = ttk.Style(root)
            badge.configure(bg=st.lookup("TFrame", "background"))
            badge.delete("all")
            badge.create_oval(2, 2, 38, 38, width=0, fill=st.lookup("NavLineOn.TFrame", "background"))
            badge.create_text(20, 20, text="ТС", font="AppBold",
                              fill=st.lookup("Accent.TButton", "foreground"))
        draw_badge()
        badge.bind("<<ThemeChanged>>", draw_badge)
        names = ttk.Frame(brand)
        brand.configure(height=1)
        ttk.Label(names, text=APP_NAME, style="Title.TLabel").pack(anchor="w")
        ttk.Label(names, text="Подбор вакансий", style="Muted.TLabel").pack(anchor="w")

        nav = ttk.Frame(top)
        nav.grid(row=1, column=0, sticky="ew", pady=(6, 0))
        brand.grid_configure(row=0)

        def nav_item(col, text, command):
            nav.columnconfigure(col, weight=1, uniform="nav")
            box = ttk.Frame(nav)
            box.grid(row=0, column=col, sticky="ew")
            btn = ttk.Button(box, text=text, style="Nav.TButton", command=command)
            btn.pack(fill="x")
            line = ttk.Frame(box, height=2, style="NavLine.TFrame")
            line.pack(fill="x")
            return btn, line

        def go_vacancies():
            self.tab_var.set(self.mode.get())
            self._on_tab_click()

        def go_leads():
            self.tab_var.set("Записи")
            self._on_tab_click()

        vac = nav_item(0, "☰  Вакансии", go_vacancies)
        leads = nav_item(1, "✎  Записи", go_leads)
        self.btn_settings = nav_item(2, "⚙  Настройки", self.open_settings)[0]
        self.btn_net = nav_item(3, "⇅  Сеть", self.open_network)[0]
        self.btn_log = nav_item(4, "▤  Журнал", self.open_log)[0]

        # полоска под вкладками плавно переезжает к выбранной
        slider = tk.Frame(nav, height=2, bd=0)
        state = {"x": 0.0, "w": 0.0, "job": None}

        def slide(*_):
            if state["job"]:
                root.after_cancel(state["job"])
                state["job"] = None
            box = (leads if self.tab_var.get() == "Записи" else vac)[0].master
            x, w = box.winfo_x(), box.winfo_width()
            if w <= 1:                      # окно ещё не показано
                return
            if not state["w"]:
                state["x"], state["w"] = x, w
            state["x"] += (x - state["x"]) * .5
            state["w"] += (w - state["w"]) * .5
            done = abs(x - state["x"]) < 6 and abs(w - state["w"]) < 6
            if done:
                state["x"], state["w"] = x, w
            slider.configure(bg=ttk.Style(root).lookup("NavLineOn.TFrame", "background"))
            slider.place(x=int(state["x"]), rely=1, y=-2, width=int(state["w"]), height=2)
            slider.lift()
            if not done:
                state["job"] = root.after(16, slide)
        nav.bind("<Configure>", lambda e: root.after_idle(slide))

        def mark_nav(*_):
            in_leads = self.tab_var.get() == "Записи"
            for (btn, line), on in ((vac, not in_leads), (leads, in_leads)):
                btn.configure(style="NavOn.TButton" if on else "Nav.TButton")
                line.configure(style="NavLine.TFrame")
            slide()
        self.tab_var.trace_add("write", mark_nav)
        mark_nav()
        self.btn_map = ttk.Button(brand, text="Карта Купер", style="Small.TButton",
                                  command=self.open_map)

        # режимы + «Обновить»
        row1 = self.mode_row = ttk.Frame(top)
        row1.grid(row=2, column=0, sticky="ew", pady=(10, 0))
        row1.columnconfigure(1, weight=1)
        mode_fr = ttk.Frame(row1)
        row1.columnconfigure(0, weight=1)
        mode_fr.grid(row=0, column=0, sticky="ew")
        for m in ("Онлайн", "Оффлайн", "Купер", "Дом Лента", "Окей"):
            ttk.Radiobutton(mode_fr, text=m, value=m, variable=self.tab_var,
                            style="Mode.Toolbutton", command=self._on_tab_click).pack(
                side="left", fill="x", expand=True, padx=2)
        # если режим поменяли из кода — кнопки вкладок следуют за ним
        self.mode.trace_add("write", lambda *_: (None if self._leads_view
                                                 else self.tab_var.set(self.mode.get())))

        # поиск
        self.query = tk.StringVar()
        self.query_tk = tk.StringVar()              # номер ТК: отдельное маленькое поле слева
        sf = self.search_fr = ttk.Frame(top)
        sf.grid(row=3, column=0, sticky="ew", pady=(6, 0))
        sf.columnconfigure(1, weight=1)
        self.entry_tk = ttk.Entry(sf, textvariable=self.query_tk, font="AppSearch", width=6, justify="center")
        self.entry_tk.grid(row=0, column=0, sticky="ns", ipady=5, padx=(0, 6))
        self.entry = ttk.Entry(sf, textvariable=self.query, font="AppSearch")
        self.entry.grid(row=0, column=1, sticky="ew", ipady=5)
        ttk.Button(sf, text="\u2715", width=3, style="Small.TButton",
                   command=self._clear_query).grid(row=0, column=2, padx=(6, 0))
        hint_tk = ttk.Label(sf, text="ТК", style="Hint.TLabel", cursor="xterm")
        hint_tk.bind("<Button-1>", lambda e: self.entry_tk.focus_set())

        def _hint_tk(*_):
            if self.query_tk.get():
                hint_tk.place_forget()
            else:
                hint_tk.place(in_=self.entry_tk, relx=0.5, rely=0.5, anchor="center")
        self.query_tk.trace_add("write", _hint_tk)
        _hint_tk()
        self.entry_tk.bind("<KeyRelease>", self.on_key)
        self.entry_tk.bind("<Escape>", lambda e: self.query_tk.set("") or self.search_vacancies())
        self.entry_tk.bind("<Return>", lambda e: self.search_vacancies())
        hint = ttk.Label(sf, text="Адрес, город или ссылка Авито", anchor="w", style="Hint.TLabel",
                         cursor="xterm")
        hint.bind("<Button-1>", lambda e: self.entry.focus_set())

        def _hint(*_):
            if self.query.get():
                hint.place_forget()
            else:
                hint.place(in_=self.entry, x=16, rely=0.5, anchor="w", relwidth=1.0, width=-30)
        self.query.trace_add("write", _hint)
        _hint()
        self.entry.bind("<KeyRelease>", self.on_key)
        self.entry.bind("<Escape>", lambda e: self.query.set("") or self.search_vacancies())
        self.entry.bind("<Return>", lambda e: (setattr(self, "_avito_failed", ""),
                                               self.search_vacancies()))
        self.entry.bind("<<Paste>>", self._paste_search)
        em = PopupMenu(root, tearoff=0)
        for lbl_, ev_ in (("Вырезать", "<<Cut>>"), ("Копировать", "<<Copy>>"),
                          ("Вставить", "<<Paste>>"), ("Выделить всё", "<<SelectAll>>")):
            em.add_command(label=lbl_, command=lambda ev=ev_: (self.entry.focus_set(),
                                                               self.entry.event_generate(ev)))
        self.entry.bind("<Button-3>", lambda e: em.tk_popup(e.x_root, e.y_root))
        root.bind_all("<Control-KeyPress>", self._on_ctrl_key)
        PopupMenu.report = self.report_error
        serve_extension(lambda: self.root.after(0, self._install_from_extension))
        report_menu = PopupMenu(root, tearoff=0)

        def report_popup(e):                     # там, где своего меню нет
            if isinstance(e.widget, tk.Misc) and not e.widget.bind("<Button-3>"):
                report_menu.tk_popup(e.x_root, e.y_root)
        root.bind_all("<Button-3>", report_popup)
        self.entry.focus_set()

        # ----- плашка состояния базы (тонкая) -----
        self.banner = ttk.Frame(top, style="Banner.TFrame", padding=(10, 4))
        self.banner.grid(row=4, column=0, sticky="ew", pady=(6, 0))
        self.banner.columnconfigure(1, weight=1)
        self.banner_lbl = ttk.Label(self.banner, text="", style="BannerBusy.TLabel")
        self.banner_lbl.grid(row=0, column=0, sticky="w")
        self.banner_info = ttk.Label(self.banner, text="", style="BannerMuted.TLabel")
        # клик по плашке с ошибкой открывает Журнал — там видно, какой лист и почему не загрузился
        for _w in (self.banner, self.banner_lbl, self.banner_info):
            _w.bind("<Button-1>", lambda e: self._banner_click())
        self.banner_info.configure(justify="right")
        self.banner_info.grid(row=0, column=1, sticky="e", padx=(12, 0))
        self.banner.bind("<Configure>", calm(self.root, lambda e: self.banner_info.configure(
            wraplength=max(150, e.width - self.banner_lbl.winfo_reqwidth() - 50))))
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
        self.btn_reset.grid = lambda *a, **k: None   # осталась кнопка «Сбросить» внизу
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
        self.f_metro.trace_add("write", self._on_filter_soon)
        self.lbl_metro = ttk.Label(filt, text="Метро:")
        self.cb_metro = ttk.Combobox(filt, textvariable=self.f_metro, width=12,
                                     postcommand=self._fill_metro)
        self._layout_metro()
        self.f_sched.trace_add("write", self._on_filter_soon)
        self.lbl_sched = ttk.Label(filt, text="График:")
        self.cb_sched = ttk.Combobox(filt, textvariable=self.f_sched, width=12,
                                     values=["(любой)"] + list(SCHED_CHOICES))
        self._layout_sched()
        filt.bind("<Configure>", calm(self.root, lambda e: self.lbl_geo.configure(wraplength=max(110, e.width - 20))))
        self._build_leads_view()

        # ----- три блока в одной панели: границы между ними можно тянуть мышью -----
        pw = self.pw = ttk.PanedWindow(root, orient="horizontal" if self._wide else "vertical")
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
        self.tree_vac.bind("<Leave>", self._warn_tip_hide, add="+")
        self.tree_vac.bind("<Left>", lambda e: self._vac_shift_col(-1))
        self.tree_vac.bind("<Right>", lambda e: self._vac_shift_col(1))
        self._vac_mark_loop()
        self._set_vac_columns(self._mode())      # столбцы под текущую вкладку
        pw.add(pane1, weight=5)
        pw.bind("<Configure>", self._sash_fix_soon, add="+")
        self._sash_drag = False
        pane1.bind("<Configure>", self._sash_fix_soon, add="+")
        pw.bind("<ButtonPress-1>", self._sash_press, add="+")
        pw.bind("<ButtonRelease-1>", self._sash_release, add="+")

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
        # ставки карточками, как в расширении; таблица остаётся под ними как источник данных
        self.rate_cards = ScrollFrame(fr2, self.t["bg"])
        self._cards_sign = None
        self.root.after(500, self._sync_rate_cards)

        # 3. ключевые поля (с прокруткой на случай очень длинного текста)
        pane3 = self.pane3 = ttk.Frame(bottom)
        pane3.grid(row=1, column=0, sticky="nsew")
        pane3.columnconfigure(0, weight=1)
        pane3.rowconfigure(1, weight=1)
        ttk.Label(pane3, text="Ключевые поля выбранной вакансии",
                  style="Section.TLabel").grid(row=0, column=0, sticky="w", pady=(8, 3))
        key_card = ttk.Frame(pane3, style="Card.TFrame", padding=(10, 8))
        key_card.grid(row=1, column=0, sticky="nsew")
        key_card.columnconfigure(0, weight=1)
        key_card.rowconfigure(0, weight=1)
        self.key_scroll = ScrollFrame(key_card, self.t["bg"])
        self.key_scroll.grid(row=0, column=0, sticky="nsew")
        key_fr = self.key_scroll.inner
        # слева — всё про адрес / магазин, справа — условия работы; график, комментарий
        # и доп. информация длинные — они идут ниже на всю ширину
        key_fr.columnconfigure(0, weight=1, uniform="kcol")
        key_fr.columnconfigure(2, weight=1, uniform="kcol")
        col_left = ttk.Frame(key_fr)
        col_left.grid(row=1, column=0, sticky="new")
        ttk.Separator(key_fr, orient="vertical").grid(row=1, column=1, sticky="ns", padx=5)
        # мигающая плашка для закрытой вакансии
        self._closed_bar = tk.Label(key_fr, text="⛔ ВАКАНСИЯ ЗАКРЫТА", bg="#c62f3b", fg="#ffffff",
                                    font="AppKeyBold", pady=4)
        self._closed_bar.grid(row=0, column=0, columnspan=3, sticky="ew", pady=(0, 4))
        self._closed_bar.grid_remove()
        self._closed_blink = None
        col_right = ttk.Frame(key_fr)
        col_right.grid(row=1, column=2, sticky="new")
        col_wide = ttk.Frame(key_fr)
        col_wide.grid(row=2, column=0, columnspan=3, sticky="ew", pady=(4, 0))
        for fr_ in (col_left, col_right, col_wide):
            fr_.columnconfigure(1, weight=1)

        self.key_labels = {}
        self.key_titles = {}
        self._key_side = {}
        key_layout = [
            (col_left, "left", 10, [
                ("адрес", "Адрес"), ("город", "Город"), ("нп", "Нас.пункт"), ("район", "Район"), ("метро", "Метро"),
                ("тк", "Номер ТК"), ("дивизион", "Дивизион"), ("тип_тк", "Тип ТК"),
                ("юрлицо", "Юр. лицо"), ("новое", "Новое")]),
            (col_right, "right", 14, [
                ("предупр", "⚠ Важно"), ("должность", "Должность"), ("объявл", "В объявлении"),
                ("услуга", "Услуга"), ("чтс", "Уровень ЧТС"),
                ("возраст", "Возраст"), ("колво", "Нужно людей"), ("ставка", "Ставка (авто)"),
                ("доход", "Доход/мес"), ("выплаты", "Выплаты"), ("ур_комм", "⚠ Ур. в комм.")]),
            (col_wide, "wide", 10, [
                ("график", "График"), ("комментарий", "Коммент."),
                ("доп_инфо", "Доп. инфо"), ("обязан", "Обязанности"), ("рядом", "Другие адреса")]),
        ]
        gap0 = self._key_gap
        for parent_, side_, tw_, items_ in key_layout:
            for i, (key, title) in enumerate(items_):
                ttl = ttk.Label(parent_, text=title + ":", width=tw_, anchor="w",
                                style="KeyTitle.TLabel", cursor="hand2")
                ttl.grid(row=i, column=0, sticky="nw", padx=(2, 4), pady=gap0)
                lbl = ttk.Label(parent_, text="—", anchor="w", wraplength=200, justify="left",
                                style="KeyBold.TLabel" if key == "ставка" else "Key.TLabel",
                                cursor="hand2")
                lbl.grid(row=i, column=1, sticky="ew", pady=gap0)
                self.key_labels[key] = lbl
                self.key_titles[key] = ttl
                self._key_side[key] = side_
                # один щелчок по названию или значению — копирует это поле
                for wdg in (ttl, lbl):
                    wdg.bind("<Button-1>", lambda e, k_=key, t_=title: self._copy_field(k_, t_))
        self._hide_warn()
        self.key_scroll.canvas.bind("<Configure>", calm(self.root, lambda e: self._rewrap_keys(e.width)), add="+")
        # правый клик по адресу (в карточке, в списке или на кнопке «Адрес») — открыть на карте, ничего лишнего на экране
        self._addr_menu = PopupMenu(self.root, tearoff=0)
        self._addr_menu.add_command(label="Открыть в 2ГИС", command=lambda: self.open_address_map("2gis"))
        self._addr_menu.add_command(label="Открыть в Яндекс.Картах", command=lambda: self.open_address_map("yandex"))
        self._addr_menu.add_separator()
        self._addr_menu.add_command(label="Копировать адрес", command=lambda: self.copy("адрес"))
        for wdg in (self.key_labels["адрес"], self.key_titles["адрес"]):
            wdg.bind("<Button-3>", self._addr_menu_popup)
        self.tree_vac.bind("<Button-3>", self._vac_row_menu)
        pw.add(bottom, weight=5)

        # ----- кнопки копирования (в две строки — помещаются в любом окне) -----
        btns = ttk.Frame(root, padding=(8, 6, 8, 0))
        btns.grid(row=3, column=0, sticky="ew")
        for c in range(5):
            btns.columnconfigure(c, weight=1, uniform="cp")
        self._field_btns = []
        for c, (txt, key) in enumerate([("Адрес", "адрес"), ("Ставка", "ставка"),
                                        ("График", "график"), ("Коммент.", "комментарий"),
                                        ("Доп. инфо", "доп_инфо")]):
            b_ = ttk.Button(btns, text=txt, style="Small.TButton",
                            command=lambda k=key: self.copy(k))
            b_.grid(row=0, column=c, sticky="ew", padx=2)
            self._field_btns.append(b_)
            if key == "адрес":
                b_.bind("<Button-3>", self._addr_menu_popup)
        act = ttk.Frame(btns)
        act.grid(row=1, column=0, columnspan=5, sticky="ew", pady=(8, 0))
        act.columnconfigure(1, weight=1)
        self.btn_reload = ttk.Button(act, text="\u21bb  Обновить",
                                     command=lambda: self.reload(auto=False))
        self.btn_reload.grid(row=0, column=0, padx=2)
        ttk.Button(act, text="Копировать всё вместе", style="Accent.TButton",
                   command=self.copy_together).grid(row=0, column=1, sticky="ew", padx=6)
        ttk.Button(act, text="Сбросить", command=self.reset_filters).grid(row=0, column=2, padx=2)
        self.status = ttk.Label(btns, text="", style="Muted.TLabel", wraplength=560,
                                justify="left")
        self.status.grid(row=2, column=0, columnspan=5, sticky="w", padx=2, pady=(6, 8))
        btns.bind("<Configure>", calm(self.root, lambda e: self.status.configure(wraplength=max(200, e.width - 20))))
        # ----- масштаб шрифта вместе с размером окна -----
        self._scale = 0.0
        self._rescale_id = None
        root.bind("<Configure>", self._on_root_configure)

        self._apply_density()
        self._apply_host_override()
        apply_network_settings(self.net_mode.get(), self.net_url.get())
        self._update_map_button()
        root.protocol("WM_DELETE_WINDOW", self._on_close)
        if self._win_state == "zoomed":
            root.after(150, lambda: root.state("zoomed"))
        root.after(600, self._restore_sash)
        if self._wide:
            root.after(150, lambda: root.state("zoomed"))
            root.after(900, lambda: self.pw.sashpos(0, int(self.pw.winfo_width() * 0.55)))
        root.after(20, self._startup_load)            # окно уже на экране; сохранённая база и вход в Google — следом
        self.root.after(1000, self._tick)

    def _startup_load(self):
        cached = load_cache()
        if cached:
            self.records, self._cache_time = cached
            self._data_sig = hash(tuple((r["gid"], r["row"], r["text"]) for r in self.records))
            self._from_cache = True
            log(f"Старт из кэша: {len(self.records)} записей от {self._cache_time}")
            self.on_mode_change()
        self.reload()

    # ---------- конфиг ----------
    def _load_config(self):
        try:
            import json
            if os.path.exists(CONFIG_FILE):
                with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                    cfg = json.load(f)
                set_year(str(cfg.get("year", "2026")))
                self.only_active.set(bool(cfg.get("only_active", True)))
                self.show_inactive.set(bool(cfg.get("show_inactive2", True)))
                if "dense" in cfg:
                    self.dense.set(bool(cfg.get("dense")))
                else:
                    self.dense.set(self.root.winfo_screenheight() < 900)      # ноутбук: сразу плотный режим
                self.inactive_color.set(str(cfg.get("inactive_color", "") or ""))
                self.topmost.set(bool(cfg.get("topmost", False)))
                self.theme_name = cfg.get("theme", self.theme_name)
                self.svc_filter_on.set(bool(cfg.get("svc_filter", False)))
                self.warn_on.set(bool(cfg.get("warn_on2", True)))
                self.copy_route.set(bool(cfg.get("copy_route", False)))
                self.rates_on.set(bool(cfg.get("rates_on", True)))
                if isinstance(cfg.get("ad_names"), str):
                    saved = cfg["ad_names"].strip()      # нетронутый старый список дополняем
                    self.ad_names.set(AD_NAMES_DEFAULT if saved == AD_NAMES_OLD else saved)
                self.metro_filter_on.set(bool(cfg.get("metro_filter", False)))
                self.sched_filter_on.set(bool(cfg.get("sched_filter", False)))
                self.show_near.set(bool(cfg.get("show_near", False)))
                self.near_count.set(str(cfg.get("near_count", "5")))
                global NEED_COORDS
                NEED_COORDS = self.show_near.get()
                if cfg.get("net_mode") in ("auto", "manual", "off", "warp"):
                    self.net_mode.set(cfg["net_mode"])
                if cfg.get("net_url"):
                    self.net_url.set(cfg["net_url"])
                self.net_ip.set(cfg.get("net_ip", "") or "")
                self.avito_px.set(cfg.get("avito_proxies", "") or "")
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
                OFF_SHEETS.clear()
                for k_ in cfg.get("off_sheets", []):
                    book_, _, gid_ = str(k_).rpartition("|")
                    if gid_.isdigit():
                        OFF_SHEETS.add((book_, int(gid_)))
                SKIP_MODES.clear()
                if cfg.get("skip_dom"):
                    SKIP_MODES.add("Дом Лента")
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
                if cfg.get("layout_mode") in ("Автоматически", "Ноутбук", "Монитор"):
                    self.layout_mode.set(cfg["layout_mode"])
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
        self._geo_api_keys = (self.yandex_geo_key.get().strip(), self.twogis_geo_key.get().strip())
        try:
            import json
            with open(CONFIG_FILE, "w", encoding="utf-8") as f:
                json.dump({
                    "year": CURRENT_YEAR,
                    "only_active": self.only_active.get(),
                    "show_inactive2": self.show_inactive.get(),
                    "dense": self.dense.get(),
                    "layout_mode": self.layout_mode.get(),
                    "inactive_color": self.inactive_color.get(),
                    "topmost": self.topmost.get(),
                    "theme": self.theme_var.get(),
                    "svc_filter": self.svc_filter_on.get(),
                    "warn_on2": self.warn_on.get(),
                    "copy_route": self.copy_route.get(),
                    "rates_on": self.rates_on.get(),
                    "ad_names": self.ad_names.get(),
                    "metro_filter": self.metro_filter_on.get(),
                    "sched_filter": self.sched_filter_on.get(),
                    "show_near": self.show_near.get(),
                    "near_count": self.near_count.get(),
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
                    "payout_on": self.payout_on.get(), "skip_dom": "Дом Лента" in SKIP_MODES,
                    "off_sheets": sorted(f"{b}|{g}" for b, g in OFF_SHEETS), "payout_fast": self.payout_fast.get(),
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
        self._arrange_filters()

    def _arrange_filters(self):
        """Фильтры ровной сеткой: по два в строке, выключенные в настройках места не занимают."""
        if not hasattr(self, "cb_sched"):
            return                                   # ещё не все поля созданы
        labels = {w.cget("text"): w for w in self.filt_fr.winfo_children() if isinstance(w, ttk.Label)}
        items = [(labels.get("Должность:"), self.cb_job, True), (labels.get("Город:"), self.cb_city, True),
                 (labels.get("Возраст:"), self.cb_age, True), (labels.get("Район:"), self.cb_dist, True),
                 (self.lbl_service, self.cb_service, self.svc_filter_on.get()),
                 (self.lbl_metro, self.cb_metro, self.metro_filter_on.get()),
                 (self.lbl_sched, self.cb_sched, self.sched_filter_on.get())]
        for col, weight in enumerate((0, 1, 0, 1, 0, 0, 0)):
            self.filt_fr.columnconfigure(col, weight=weight, uniform="filters" if weight else "")
        n = 0
        for label, box, shown in items:
            if not shown:
                label.grid_remove()
                box.grid_remove()
                continue
            row, col = n // 2, n % 2 * 2
            label.grid(row=row, column=col, columnspan=1, sticky="w", pady=(6 if row else 0, 0))
            box.grid(row=row, column=col + 1, columnspan=1, sticky="ew", padx=(4, 8), pady=(6 if row else 0, 0))
            n += 1
        self.lbl_geo.grid(row=(n + 1) // 2, column=0, columnspan=4, sticky="w", pady=(4, 0))

    def _layout_sched(self):
        if self.sched_filter_on.get():
            self.lbl_sched.grid(row=3, column=0, sticky="w", pady=(6, 0))
            self.cb_sched.grid(row=3, column=1, columnspan=3, sticky="ew", padx=(4, 8), pady=(6, 0))
        else:
            self.lbl_sched.grid_remove()
            self.cb_sched.grid_remove()
            if self.f_sched.get():
                self.f_sched.set("")
        self._arrange_filters()

    def _toggle_sched(self):
        self._layout_sched()
        self._save_config()

    def _layout_metro(self):
        if self.metro_filter_on.get():
            self.lbl_metro.grid(row=2, column=0, sticky="w", pady=(6, 0))
            self.cb_metro.grid(row=2, column=1, columnspan=3, sticky="ew", padx=(4, 8), pady=(6, 0))
        else:
            self.lbl_metro.grid_remove()
            self.cb_metro.grid_remove()
            if self.f_metro.get():
                self.f_metro.set("")
        self._arrange_filters()

    def _fill_metro(self):
        """Станции рядом с вакансиями текущей вкладки (и выбранного города)."""
        mode = self._mode()
        sheets = set(MODES.get(mode, {}).get("vacancies", []))
        city = norm(self.f_city.get() or "").strip()
        city = "" if city.startswith("(") else city
        names = set()
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in sheets:
                continue
            nn = _ev_entry(rec)[2]
            if city and city not in nn["city"]:
                continue
            for st in (_DISTRICTS.get(nn["gk"]) or {}).get("m") or []:
                names.add(st.get("name", ""))
        names.discard("")
        self.cb_metro.configure(values=["(любое)"] + sorted(names))

    def on_metro_filter_toggle(self):
        self._save_config()
        self._layout_metro()
        self._layout_sched()
        self.search_vacancies()

    def _hide_warn(self):
        """Пока вакансия не выбрана, строки «Важно» нет вообще."""
        if "предупр" in self.key_labels:
            self.key_labels["предупр"].grid_remove()
            self.key_titles["предупр"].grid_remove()

    def _warn_tip(self, event):
        """Подсказка красным при наведении мыши на вакансию в списке."""
        row = self.tree_vac.identify_row(event.y)
        words = []
        if row and self.warn_on.get():
            try:
                rec = self.vacancies[int(row)]
                k = extract_vacancy(rec)
                limit_picker_age(rec, k)
                words = vacancy_warnings(k)
            except (ValueError, IndexError):
                pass
        if not words:
            self._warn_tip_hide()
            return
        tip = getattr(self, "_tip", None)
        if tip is None:
            tip = self._tip = tk.Label(self.root, bg="#2b1416", fg="#ff4d4d", bd=1, relief="solid",
                                       padx=6, pady=3, justify="left", font="TkDefaultFont")
        tip.config(text="⚠ " + "; ".join(words), wraplength=max(200, self.root.winfo_width() - 40))
        tip.update_idletasks()
        x = event.x_root - self.root.winfo_rootx() + 14
        y = event.y_root - self.root.winfo_rooty() + 18
        tip.place(x=max(0, min(x, self.root.winfo_width() - tip.winfo_reqwidth() - 4)), y=y)
        tip.lift()

    def _warn_tip_hide(self, event=None):
        if getattr(self, "_tip", None) is not None:
            self._tip.place_forget()

    # ---------- Купер: переключатель «Тарифы | Точки» ----------
    def _build_cooper_view(self):
        bar = self._coop_bar = ttk.Frame(self.pane2)
        self._coop_tab = "rates"
        self._coop_btn_rates = ttk.Button(bar, text="Тарифы", style="Small.TButton",
                                          command=lambda: self._cooper_show("rates"))
        self._coop_btn_points = ttk.Button(bar, text="Точки", style="Small.TButton",
                                           command=lambda: self._cooper_show("points"))
        self._coop_btn_rates.pack(side="left", padx=(0, 4))
        self._coop_btn_points.pack(side="left")
        ttk.Button(bar, text="Карта", style="Small.TButton",
                   command=self.open_map).pack(side="left", padx=(4, 0))
        rf = self._coop_rates_fr = ttk.Frame(self.pane2)
        rf.columnconfigure(0, weight=1)
        rf.rowconfigure(1, weight=1)
        self._coop_note = ttk.Label(rf, text="", justify="left", wraplength=540)
        self._coop_note.grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 4))
        cols = (("city", "Город", 130), ("type", "Доставка", 110), ("role", "Кто", 140),
                ("hour", "₽/час", 55), ("shift", "Смена", 65), ("month", "Месяц", 70))
        rt = self._coop_rates = ttk.Treeview(rf, columns=[c[0] for c in cols], show="headings",
                                             selectmode="browse", height=4)
        for key, title, width in cols:
            rt.heading(key, text=title)
            rt.column(key, width=width, minwidth=45, stretch=True)
        rt.grid(row=1, column=0, sticky="nsew")
        rsb = ttk.Scrollbar(rf, orient="vertical", command=rt.yview)
        rsb.grid(row=1, column=1, sticky="ns")
        rt.configure(yscrollcommand=rsb.set)
        rt.bind("<<TreeviewSelect>>", self._cooper_rate_select)
        duty = self._coop_duty = ttk.Label(rf, text="", justify="left", wraplength=540)
        duty.grid(row=2, column=0, columnspan=2, sticky="w", pady=(4, 0))

        def show_duties(_event=None):
            sel = rt.selection()
            items = cooper_duties(rt.set(sel[0], "role")) if sel else ()
            duty.config(text="Обязанности:\n" + "\n".join("• " + x for x in items) if items else "")

        rt.bind("<<TreeviewSelect>>", show_duties, add="+")
        rt.bind("<Double-1>", lambda e: self.open_rate())

        fr = self._coop_fr = ttk.Frame(self.pane2)
        fr.columnconfigure(0, weight=1)
        fr.rowconfigure(1, weight=1)
        head = ttk.Frame(fr)
        head.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 4))
        self._coop_info = ttk.Label(head, text="Загружаю точки…", justify="left")
        self._coop_info.pack(anchor="w")
        self._coop_chips = ttk.Frame(head)          # фильтр по значкам
        self._coop_chips.pack(anchor="w")
        self._coop_kind = ""
        tree = self._coop_tree = ttk.Treeview(fr, show="tree", selectmode="browse", height=4)
        tree.grid(row=1, column=0, sticky="nsew")
        tree.column("#0", width=900, stretch=True)
        vsb = ttk.Scrollbar(fr, orient="vertical", command=tree.yview)
        vsb.grid(row=1, column=1, sticky="ns")
        tree.configure(yscrollcommand=vsb.set)
        ttk.Button(fr, text="Копировать выбранную точку", style="Small.TButton",
                   command=self._cooper_copy_point).grid(row=2, column=0, sticky="w", pady=(4, 0))
        ttk.Button(fr, text="Показать на карте", style="Small.TButton",
                   command=self._cooper_show_point).grid(row=2, column=0, sticky="e", pady=(4, 0))
        self._coop_points = None          # None — ещё не читали
        self._coop_loading = False
        self._coop_texts = {}

    def _cooper_show(self, name):
        self._coop_tab = name
        self.tree_rate.master.grid_remove()
        if name == "points":
            self._coop_rates_fr.grid_remove()
            self._coop_fr.grid(row=1, column=0, sticky="nsew")
            self._cooper_points_refresh()
        else:
            self._coop_fr.grid_remove()
            self._coop_rates_fr.grid(row=1, column=0, sticky="nsew")

    def _cooper_rates_refresh(self):
        if not hasattr(self, "_coop_bar"):
            return
        number = re.compile(r"\d[\d\s\u00a0]*")
        self._coop_rates.delete(*self._coop_rates.get_children())
        self.current_rate = None
        notes = []
        for i, rec in enumerate(self.rates[:MAX_RESULTS]):
            cells = [str(c).strip() for c in rec.get("cells", [])]
            nums = [c for c in cells if number.fullmatch(c)]
            if not nums:                      # пояснения из таблицы («Возраст с 16 лет») — в подпись
                notes += [c for c in cells if "возраст" in c.lower() and len(c) < 60]
                continue
            self._coop_rates.insert("", "end", iid=str(i), values=[
                rec.get("coop_city") or "", rec.get("coop_type") or "", rec.get("coop_role") or "",
                *(nums + ["", "", ""])[:3]])
        lines = ["Доход примерный, не гарантия." + (f" {notes[0]}." if notes else "")]
        pay = self._payout_value()
        if pay:
            lines.append(f"Выплаты: {pay}")
        if len(self.rates) > MAX_RESULTS:
            lines.append("Показано не всё — введите город в поиск.")
        self._coop_note.configure(text="\n".join(lines))

    def _cooper_rate_select(self, _event=None):
        sel = self._coop_rates.selection()
        if sel:
            self.current_rate = self.rates[int(sel[0])]
            self.tree_rate.selection_set(sel[0])      # «Открыть строку» работает как раньше

    def _cooper_layout(self):
        """В Купере поля «Должность», «Город» и прочие фильтры не нужны: всё ищется одной строкой."""
        if not hasattr(self, "_coop_bar"):
            self._build_cooper_view()
        if not self.pw.winfo_manager():      # открыт другой раздел (например «Записи») — не трогаем
            return
        if self._mode() == "Купер":
            if str(self.filt_fr.winfo_manager()):
                self.filt_fr.grid_remove()
            self._coop_bar.grid(row=0, column=0, sticky="e", pady=(8, 3))
            # карточка вакансии и кнопки «Адрес», «Ставка»… здесь пустые — отдаём место тарифам
            self.pane3.grid_remove()
            self.bottom.rowconfigure(0, weight=1)
            self.bottom.rowconfigure(1, weight=0)
            for b in self._field_btns:
                b.grid_remove()
            self._cooper_rates_refresh()
            self._cooper_show(self._coop_tab)
            self._cooper_points_refresh()
        else:
            self._coop_bar.grid_remove()
            self._coop_fr.grid_remove()
            self._coop_rates_fr.grid_remove()
            self.tree_rate.master.grid()
            self.filt_fr.grid()
            self.pane3.grid()
            for b in self._field_btns:
                b.grid()

    def _cooper_load_points(self):
        if self._coop_loading:
            return
        self._coop_loading = True
        result = []

        def work():
            try:
                import kuper_map as km
                for name in ("kuper_map.kml", "kuper.kml"):
                    path = os.path.join(BASE, name)
                    if os.path.exists(path):
                        with open(path, "rb") as f:
                            data = km.unwrap_kml(f.read())
                        break
                else:
                    data = km.download_best(km.MAP_ID, log)
                result.append([o for o in km.parse_kml(data)["objects"] if o["kind"] == "point"])
            except Exception:
                log("Точки Купера не загрузились", exc=True)
                result.append(None)

        def wait():
            if not result:
                self.root.after(200, wait)
                return
            self._coop_loading = False
            self._coop_points = result[0] if result[0] is not None else []
            self._cooper_points_refresh()

        threading.Thread(target=work, daemon=True).start()
        self.root.after(200, wait)

    def _cooper_points_refresh(self):
        if not hasattr(self, "_coop_bar") or self._mode() != "Купер":
            return
        if not self._coop_points:
            if self._coop_points is None:
                self._cooper_load_points()
            else:
                self._coop_info.configure(text="Точки не загрузились. Положите файл карты kuper.kml "
                                               "рядом с программой и перезапустите её.")
            return
        words = self._query_words()
        found = cooper_points_find(self._coop_points, words)
        self._coop_btn_points.configure(text=f"Точки ({len(found)})")
        counts = {}
        for p in found:
            counts[cooper_pin_label(p)] = counts.get(cooper_pin_label(p), 0) + 1
        if self._coop_kind not in counts:
            self._coop_kind = ""
        self._coop_info.configure(text=f"Всего точек: {len(found)}. Нажмите значок, чтобы увидеть только его адреса.")
        for w in self._coop_chips.winfo_children():
            w.destroy()
        chips = [("", "все", len(found))] + [(k, k, n) for k, n in sorted(counts.items(), key=lambda x: -x[1])]
        for i, (kind, title, n) in enumerate(chips):
            ttk.Button(self._coop_chips, text=f"{title}: {n}",
                       style="Accent.TButton" if kind == self._coop_kind else "Small.TButton",
                       command=lambda k=kind: self._cooper_filter(k)).grid(
                row=i // 3, column=i % 3, sticky="ew", padx=(0, 4), pady=(0, 3))
        if self._coop_kind:
            found = [p for p in found if cooper_pin_label(p) == self._coop_kind]
        tree = self._coop_tree
        tree.delete(*tree.get_children())
        self._coop_texts = {}
        for p in found:
            lines = no_links(f"{p['name']}\n{p['desc']}").split("\n")
            if not lines[0]:
                continue
            color = (p.get("color") or "").lstrip("#").lower()
            tree.tag_configure("pin" + color, foreground=_PIN_TEXT.get(color, ""))
            node = tree.insert("", "end", text=f"● {cooper_pin_label(p)} — {lines[0]}", tags=("pin" + color,))
            self._coop_texts[node] = "\n".join(lines)
            for line in lines[1:]:                 # маршрут и контакты — по нажатию на стрелку
                child = tree.insert(node, "end", text=line)
                self._coop_texts[child] = self._coop_texts[node]

    # ---------- карта Купер: та же готовая Google-карта, что в расширении ----------
    def _cooper_show_point(self):
        sel = self._coop_tree.selection()
        if not sel:
            self.set_status("Сначала выберите точку в списке")
            return
        self.open_map(self._coop_texts.get(sel[0], "").split("\n")[0])

    def _cooper_filter(self, kind):
        self._coop_kind = kind
        self._cooper_points_refresh()

    def _cooper_copy_point(self):
        sel = self._coop_tree.selection()
        if sel:
            self.root.clipboard_clear()
            text = self._coop_texts.get(sel[0], "")
            self.root.clipboard_append(no_contacts(text if self.copy_route.get() else text.split("\n")[0]).strip())
            self.set_status("Точка скопирована")

    def _apply_rates_visibility(self):
        """Блок ставок можно скрыть; в Купере он остаётся — там это и есть содержимое вкладки."""
        if self.rates_on.get() or self._mode() == "Купер":
            self.pane2.grid()
        else:
            self.pane2.grid_remove()
        try:
            self._cooper_layout()
        except Exception:
            log("Не удалось перестроить вкладку Купер", exc=True)

    def on_rates_toggle(self):
        self._save_config()
        self._apply_rates_visibility()

    def on_warn_toggle(self):
        self._save_config()
        self._refresh_key_labels()

    def on_svc_filter_toggle(self):
        self._save_config()
        self._layout_filters()
        self.search_vacancies()

    def _clear_query(self):
        self.query.set("")
        self.query_tk.set("")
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
        A = dict(A, **{"break": 1})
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
                data, sig, err = read_gsheet_source(src) if is_gsheet_source(src) else read_update_source(src, fresh=manual)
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
                            if rv in read_bad_versions() and not picked:
                                log(f"Версия {rv} отмечена как неудачная (откат) — не ставлю")
                                res = ("same", rv)
                            elif ((_version_key(rv) > _version_key(APP_VERSION) or (picked and rv != APP_VERSION))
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
        """Плашка «Доступно обновление — Установить» внизу окна: ставит программу и расширение."""
        if getattr(self, "_upd_bar", None):
            self._upd_bar.destroy()
        bar = self._upd_bar = ttk.Frame(self.root, padding=8, relief="solid", borderwidth=1)
        bar.place(relx=0.5, rely=1.0, y=-8, anchor="s", relwidth=0.96)
        label = ttk.Label(bar, text=f"Доступно обновление {self._update_ready}")
        label.pack(side="left")

        def install():
            button.state(["disabled"])
            label.config(text="Устанавливаю…")

            def work():
                update_extension()                       # свежее расширение — до перезапуска
                mark_install()
                self.root.after(0, self.restart_app)
            threading.Thread(target=work, daemon=True).start()

        ttk.Button(bar, text="✕", width=3, command=bar.destroy).pack(side="right")
        button = ttk.Button(bar, text="Установить", command=install)
        button.pack(side="right", padx=(0, 6))

    def rollback_version(self):
        """Вернуть прошлую версию программы (резервная копия, которую лаунчер делает при каждом обновлении).
        Текущая версия отмечается как неудачная — автообновление её заново не поставит, пока не выйдет новая."""
        if not UPDATE_APP_PATH:
            messagebox.showinfo("Откат", "Откат работает, когда программа запущена через лаунчер (exe).",
                                parent=self._set_win if getattr(self, "_set_win", None) else self.root)
            return
        parent = self._set_win if getattr(self, "_set_win", None) else self.root
        prev = UPDATE_APP_PATH[:-3] + ".prev.py"
        pv = file_app_version(prev)
        if not pv:
            messagebox.showinfo("Откат", "Прошлой версии пока нет: программа ещё не обновлялась.", parent=parent)
            return
        if pv == APP_VERSION:
            messagebox.showinfo("Откат", f"Прошлая версия совпадает с текущей ({pv}) — возвращать нечего.", parent=parent)
            return
        if not messagebox.askyesno(
                "Вернуть прошлую версию",
                f"Сейчас: {APP_VERSION}\nПрошлая: {pv}\n\nВернуть прошлую версию и перезапустить программу?\n"
                "Текущая версия больше не будет ставиться автоматически, пока не выйдет новая.", parent=parent):
            return
        try:
            with open(prev, "rb") as f:
                data = f.read()
            if validate_script(data.decode("utf-8-sig")):
                raise ValueError("файл прошлой версии повреждён")
            with open(UPDATE_APP_PATH, "rb") as f:                 # текущую сохраняем как «прошлую» (можно откатиться назад)
                cur = f.read()
            tmp = UPDATE_APP_PATH + ".new"
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, UPDATE_APP_PATH)
            with open(prev, "wb") as f:
                f.write(cur)
            with open(bad_versions_file(), "a", encoding="utf-8") as f:
                f.write(APP_VERSION + "\n")
            log(f"Откат: {APP_VERSION} -> {pv}; версия {APP_VERSION} отмечена как неудачная")
        except Exception as e:
            log("Откат не удался", exc=True)
            messagebox.showerror("Откат", f"Не удалось вернуть прошлую версию:\n{type(e).__name__}: {e}", parent=parent)
            return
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
        order = {"error": 0, "stale": 1, "ok": 2, "wait": 2, "off": 3}
        items = sorted(SHEET_STATUS.values(),
                       key=lambda x: (order.get(x.get("state"), 3), x.get("book", ""), x.get("title", "")))
        out = []
        self._ds_keys = [(x["book"], x["gid"]) for x in items]
        for x in items:
            st = x.get("state")
            label = {"ok": "☑ загружен", "stale": "☑ ⚠ старые данные", "error": "☑ ✕ нет данных",
                     "wait": "☑ ждёт обновления", "off": "☐ отключён"}.get(st, "?")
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
        tr.tag_configure("stale", foreground=self.t["warn"])
        tr.tag_configure("error", foreground=self.t["err"])
        tr.tag_configure("off", foreground="#808080")
        tr.bind("<Button-1>", self._toggle_sheet)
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

    def _toggle_sheet(self, e):
        """Щелчок по галочке: лист перестаёт загружаться и не вызывает предупреждений."""
        tr = self._ds_tree
        iid = tr.identify_row(e.y)
        if not iid or tr.identify_column(e.x) != "#1":
            return
        key = self._ds_keys[int(iid[1:])]
        on = key in OFF_SHEETS
        (OFF_SHEETS.discard if on else OFF_SHEETS.add)(key)
        st = SHEET_STATUS.get(f"{key[0]}|{key[1]}")
        if st:
            st.update(state="wait" if on else "off", why="")
        self._save_config()
        self._refresh_data_state()
        self.reload(auto=False)
        return "break"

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
            head += "\nГалочка слева: щёлкните, чтобы не загружать лист"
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
        extra = (self.mode_row, self.banner, self.btn_reload.master.master)
        if on:
            for w in extra:
                w.grid_remove()
            self.btn_map.pack_forget()
            self.search_fr.grid_remove()
            self.filt_fr.grid_remove()
            self.pw.grid_remove()
            self.leads_fr.grid(row=2, column=0, sticky="nsew", padx=8, pady=(8, 8))
            self._leads_refresh()
            self.leads_in.focus_set()
        else:
            self.leads_fr.grid_remove()
            for w in extra:
                w.grid()
            self.search_fr.grid()
            self.filt_fr.grid()
            self.pw.grid()
            self._apply_rates_visibility()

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
        ttk.Button(inp, text="Записать кандидата", style="Accent.TButton",
                   command=self._leads_add_from_input).grid(row=2, column=0, sticky="ew", pady=(8, 0))
        hint = ttk.Label(fr, text="Выберите проект и вставьте ссылку (или несколько) на лида — запись "
                                  "добавится сама. Дубли не добавляются.", style="Muted.TLabel",
                         wraplength=420, justify="left")
        hint.grid(row=2, column=0, sticky="w", pady=(6, 10))
        fr.bind("<Configure>", lambda e: hint.configure(wraplength=max(200, e.width - 8)), add="+")
        # вставка = сразу запись; Enter тоже добавляет, Shift+Enter — новая строка
        self.leads_in.bind("<<Paste>>", lambda e: self.root.after(60, self._leads_add_from_input))
        self.leads_in.bind("<Return>", lambda e: (self._leads_add_from_input(), "break")[1])
        self.leads_in.bind("<Shift-Return>", lambda e: None)
        pm = PopupMenu(self.root, tearoff=0)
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
        for cid, title, w_, st in (("time", "Дата и время", 110, False), ("proj", "Проект", 90, False),
                                   ("lead", "Лид", 80, False),
                                   ("note", "Заметка", 100, True), ("url", "Ссылка", 170, True)):
            self.leads_tree.heading(cid, text=title)
            self.leads_tree.column(cid, width=w_, minwidth=60, stretch=st, anchor="w")
        vsb = ttk.Scrollbar(mid, orient="vertical", command=self.leads_tree.yview)
        self.leads_tree.configure(yscrollcommand=vsb.set)
        self.leads_tree.grid(row=2, column=0, sticky="nsew")
        vsb.grid(row=2, column=1, sticky="ns")
        self.leads_tree.bind("<Double-1>", lambda e: self._leads_open())
        self.leads_tree.bind("<Delete>", lambda e: self._leads_delete())
        self.leads_tree.bind("<Control-z>", lambda e: self._leads_undo())
        menu = PopupMenu(self.root, tearoff=0)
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
        def place(n, text, cmd):
            b = ttk.Button(btns, text=text, command=cmd)
            b.grid(row=n // 3, column=n % 3, sticky="ew", padx=3, pady=3)
            return b
        for c in range(3):
            btns.columnconfigure(c, weight=1, uniform="leads")
        place(0, "Открыть", self._leads_open)
        place(1, "Копировать", self._leads_copy_links)
        place(2, "Заметка", self._leads_edit_note)
        self._leads_proj_btn = place(3, "Проект ▾", lambda: self._leads_project_menu(self._leads_proj_btn))
        place(4, "Удалить", self._leads_delete)
        place(5, "В Excel", self._leads_export)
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
        m = PopupMenu(self.root, tearoff=0)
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
                self.lbl_rates_title.configure(text="Купер")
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
        self._apply_rates_visibility()
        # районы относятся к городу текущего поиска — при смене вкладки начинаем заново
        try:
            self._dist_city = ""
            self.f_dist.set("")
            self.f_metro.set("")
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
                    fw, fh = screen_fit(self.root, gw, gh)           # сохранённый размер мог быть с другого монитора
                    gy2 = max(ry, min(gy, ry + rh - fh - 60))
                    return f"{fw}x{fh}{'+' if gx >= 0 else '-'}{abs(gx)}{'+' if gy2 >= 0 else '-'}{abs(gy2)}"
            except (ValueError, tk.TclError):
                pass
        w, h = screen_fit(self.root, w, h)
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
        except (tk.TclError, AttributeError):
            pass

    def _restore_sash(self):
        self._ensure_list_min()

    def _sash_fix_soon(self, _e=None):
        if getattr(self, "_sash_fix_id", None):
            try:
                self.root.after_cancel(self._sash_fix_id)
            except Exception:
                pass
        self._sash_fix_id = self.root.after(150, self._ensure_list_min)

    def _ensure_list_min(self):
        """Высота списка вакансий — постоянная доля высоты окна. Вкладки, поиск и число ставок
        её не меняют; изменить можно только мышью за разделитель или размером окна."""
        self._sash_fix_id = None
        try:
            if self._wide or self._sash_drag or len(self.pw.panes()) != 2:
                return
            h, win = self.pw.winfo_height(), self.root.winfo_height()
            if h < 150:
                return
            mine = load_sizes().get("list")
            if mine:
                need = max(120, min(int(mine), h - 200))
            else:
                need = max(120, min(int(win * 0.3), h - 480))
            if abs(self.pw.sashpos(0) - need) > 2:
                self.pw.sashpos(0, need)
        except (tk.TclError, AttributeError):
            pass

    def _sash_press(self, _e=None):
        self._sash_drag = True

    def _sash_release(self, _e=None):
        self._sash_drag = False
        try:
            if not self._wide and len(self.pw.panes()) == 2:
                self._sash_ratio = round(self.pw.sashpos(0) / max(1, self.root.winfo_height()), 4)
                save_size("list", self.pw.sashpos(0))
                self._save_config()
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
        self._rescale_id = self.root.after(320, self._apply_scale)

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
        dpi = self.root.winfo_fpixels("1i") / 96          # 1.0 при 100%, 1.5 при 150%
        # маленькое окно больше не уменьшает шрифт ниже выбранного в настройках
        sc = max(1.0, min(1.7, min(w / (BASE_W * dpi), h / (BASE_H * dpi)))) * UI["font"]
        if abs(sc - self._scale) < 0.02:
            return
        self._scale = sc
        scale_fonts(sc)
        ttk.Style(self.root).configure("Treeview", rowheight=tree_row_h())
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

        def fit_settings():     # окно настроек по ширине вкладок при любом шрифте
            if not w.winfo_exists():
                return
            import tkinter.font as tkfont
            font = tkfont.nametofont("AppBold")
            tabs = sum(font.measure(nb.tab(i, "text")) + 26 for i in nb.tabs()) + 50
            wide = min(max(820, tabs, w.winfo_reqwidth()), w.winfo_screenwidth() - 40)
            high = min(max(560, w.winfo_reqheight()), w.winfo_screenheight() - 90)
            w.geometry(f"{wide}x{high}+20+20")
        w.after(80, fit_settings)
        nb.pack(side="top", fill="both", expand=True)

        def _tab(title):
            f_ = ttk.Frame(nb, padding=16)
            nb.add(f_, text=f"  {title}  ")
            return f_
        tab_look, tab_list, tab_data = _tab("Внешний вид"), _tab("Список вакансий"), _tab("Данные")
        tab_proj = _tab("Проекты (Оффлайн)")
        tab_inc, tab_pay, tab_upd = _tab("Доход"), _tab("Выплаты"), _tab("Обновление программы")

        # --- Год таблиц потребности ---
        yearf = ttk.LabelFrame(tab_data, text=" Таблицы потребности ", padding=12)
        yearf.grid(row=10, column=0, sticky="ew", pady=(10, 0))
        ttk.Label(yearf, text="Год (Онлайн и Оффлайн):").pack(side="left")
        year_box = ttk.Combobox(yearf, values=list(YEAR_SHEETS), state="readonly", width=8)
        year_box.set(CURRENT_YEAR)
        year_box.pack(side="left", padx=(8, 0))

        def change_year(_event=None):
            if self._loading:                    # посреди загрузки листы не меняем
                year_box.set(CURRENT_YEAR)
                return
            set_year(year_box.get())
            self._save_config()
            self.reload()

        year_box.bind("<<ComboboxSelected>>", change_year)

        # --- Вход в Google (вкладка «Данные») ---
        accf = ttk.LabelFrame(tab_data, text=" Вход в Google ", padding=12)
        accf.grid(row=9, column=0, sticky="ew", pady=(10, 0))
        acc = ttk.Label(accf, text="Узнаю почту…")
        acc.pack(side="left")

        def show_email(text):
            if acc.winfo_exists():
                acc.configure(text=text)

        def ask_email():
            def work():
                mail = account_email()
                text = (f"Вход выполнен: {mail}" if mail else
                        "Почта неизвестна — нажмите «Войти в Google»")
                self.root.after(0, lambda: show_email(text))
            threading.Thread(target=work, daemon=True).start()

        def relogin():
            if self._loading:
                show_email("Идёт загрузка — повторите, когда она закончится")
                return
            _drop_token()
            self.service = None
            self._want_login = True
            show_email("Подтвердите вход в браузере, затем откройте настройки снова")
            self.reload()

        ttk.Button(accf, text="Войти в Google", command=relogin).pack(side="right")
        ask_email()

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
        ttk.Label(vrow, text="Компоновка интерфейса:").grid(row=4, column=0, sticky="w", pady=3)
        cbl = ttk.Combobox(vrow, textvariable=self.layout_mode,
                           values=("Автоматически", "Ноутбук", "Монитор"),
                           state="readonly", width=18)
        cbl.grid(row=4, column=1, sticky="w", padx=(8, 0))
        ttk.Label(vrow, text="Ноутбук — разделённые панели; монитор — прежняя компоновка. Применится после перезапуска.",
                  style="Muted.TLabel").grid(row=5, column=0, columnspan=2, sticky="w", pady=(2, 5))
        ttk.Label(vrow, text="Строки полей:").grid(row=6, column=0, sticky="w", pady=3)
        cbg = ttk.Combobox(vrow, textvariable=self.key_gap_name, values=list(KEYGAP_CHOICES), state="readonly", width=14)
        cbg.grid(row=6, column=1, sticky="w", padx=(8, 0))
        for c_ in (cbf, cbp, cbg):
            c_.bind("<<ComboboxSelected>>", lambda _e: self.on_ui_change())
        cbw.bind("<<ComboboxSelected>>", lambda _e: self.on_window_preset())
        ttk.Checkbutton(look, text="Поверх всех окон", variable=self.topmost,
                        command=self.toggle_top).grid(row=1, column=0, sticky="w", pady=(8, 0))
        ttk.Checkbutton(look, text="Плотный режим (меньше отступов, больше вакансий на экране)",
                        variable=self.dense, command=self.on_ui_change).grid(row=2, column=0, sticky="w", pady=(4, 0))
        cbl.bind("<<ComboboxSelected>>", lambda _e: self._save_config())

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
        ttk.Checkbutton(showf, text="Показывать неактуальные красным (внизу списка)",
                        variable=self.show_inactive, command=self.on_filter_change).grid(
            row=1, column=0, sticky="w", pady=3)
        ttk.Label(showf, text="Работает вместе с «Только актуальные». Цвет настраивается во вкладке «Внешний вид».",
                  style="Muted.TLabel", wraplength=640).grid(row=2, column=0, sticky="w", padx=(24, 0))
        ttk.Checkbutton(showf, text="Метка «новое» на вакансиях (сутки)", variable=self.new_marks,
                        command=self.on_new_marks_toggle).grid(row=3, column=0, sticky="w", pady=(8, 3))
        ttk.Checkbutton(showf, text="Показывать фильтр «Услуга» в поиске", variable=self.svc_filter_on,
                        command=self.on_svc_filter_toggle).grid(row=4, column=0, sticky="w", pady=3)
        ttk.Checkbutton(showf, text="Купер: копировать маршрут вместе с адресом", variable=self.copy_route,
                        command=self._save_config).grid(row=30, column=0, sticky="w", pady=3)
        ttk.Checkbutton(showf, text="Предупреждения по вакансии (возраст, опыт, пол)", variable=self.warn_on,
                        command=self.on_warn_toggle).grid(row=5, column=0, sticky="w", pady=3)
        ttk.Checkbutton(showf, text="Расстояния до других адресов (в ключевых полях)", variable=self.show_near,
                        command=self._toggle_near).grid(row=32, column=0, sticky="w", pady=3)
        nearf = ttk.Frame(showf)
        nearf.grid(row=33, column=0, sticky="w", pady=3)
        ttk.Label(nearf, text="Сколько соседних адресов:").pack(side="left")
        near_box = ttk.Combobox(nearf, textvariable=self.near_count, values=["3", "4", "5"], state="readonly", width=4)
        near_box.pack(side="left", padx=(8, 0))
        near_box.bind("<<ComboboxSelected>>", lambda _e: self._save_config())
        ttk.Checkbutton(showf, text="Показывать фильтр «График» в поиске", variable=self.sched_filter_on,
                        command=self._toggle_sched).grid(row=31, column=0, sticky="w", pady=3)
        ttk.Checkbutton(showf, text="Показывать фильтр «Метро» в поиске", variable=self.metro_filter_on,
                        command=self.on_metro_filter_toggle).grid(row=6, column=0, sticky="w", pady=3)
        ttk.Checkbutton(showf, text="Показывать блок «Ставки по городу»", variable=self.rates_on,
                        command=self.on_rates_toggle).grid(row=7, column=0, sticky="w", pady=3)
        ttk.Label(showf, text="Как называть в объявлении (должность = название):").grid(
            row=8, column=0, sticky="w", pady=(8, 2))
        ads = tk.Text(showf, height=4, width=46, wrap="none")
        ads.insert("1.0", self.ad_names.get())
        ads.grid(row=9, column=0, sticky="ew")

        def save_ads(_event=None):
            self.ad_names.set(ads.get("1.0", "end").strip())
            self._save_config()
            self._refresh_key_labels()
        ads.bind("<FocusOut>", save_ads)
        ads.bind("<KeyRelease>", save_ads)

        # --- Данные ---
        updf = ttk.LabelFrame(tab_data, text=" Обновление базы ", padding=12)
        updf.grid(row=0, column=0, sticky="ew")
        ttk.Label(updf, text="Автообновление базы:").grid(row=0, column=0, sticky="w", pady=3)
        ref_labels = {"каждые 5 минут": 5, "каждые 15 минут": 15,
                      "каждые 5 минут": 30, "только вручную": 0}
        cur = next((k for k, v in ref_labels.items() if v == self.refresh_min.get()),
                   "каждые 5 минут")
        rv = tk.StringVar(value=cur)
        cbr = ttk.Combobox(updf, textvariable=rv, values=list(ref_labels), state="readonly", width=18)
        cbr.grid(row=0, column=1, sticky="w", padx=(8, 0))
        skip_dom = tk.BooleanVar(value="Дом Лента" in SKIP_MODES)
        ttk.Checkbutton(updf, text="Не загружать таблицы «Дом Лента»", variable=skip_dom,
                        command=lambda: (SKIP_MODES.add if skip_dom.get() else SKIP_MODES.discard)("Дом Лента")
                        ).grid(row=20, column=0, columnspan=2, sticky="w", pady=3)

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
        ttk.Button(upd_fr, text="Вернуть прошлую версию", command=self.rollback_version).grid(
            row=5, column=0, sticky="w", pady=(10, 0))
        ttk.Label(upd_fr, text="Если после обновления что-то стало работать хуже — вернёт предыдущую версию.",
                  style="Muted.TLabel").grid(row=5, column=1, columnspan=2, sticky="w", padx=8, pady=(10, 0))
        ttk.Label(upd_fr, text=f"Без папок и сети: положите присланный файл TVS_update.zip в папку программы — "
                               f"{APP_DIR}", style="Muted.TLabel", wraplength=700).grid(
            row=4, column=0, columnspan=3, sticky="w", pady=(6, 0))
        ttk.Checkbutton(upd_fr, text="Проверять автоматически (при запуске и раз в 5 минут)",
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
        UI["dense"] = bool(self.dense.get()) or self._wide
        self.on_theme_change()
        self._apply_density()

    def on_window_preset(self):
        w_, h_ = preset_size(self.root, self.win_preset.get())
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
        # карта открывается кнопкой «Карта» рядом с «Тарифы» и «Точки» — верхняя кнопка не нужна
        self.btn_map.pack_forget()

    def open_map(self, query=None):
        """Встроенное окно карты; набранный в поиске город (или выбранная точка) сразу ищется в нём."""
        if query is None:
            query = " ".join(self._query_words()) if self._mode() == "Купер" else ""

        def apply():
            w_ = getattr(self, "_map_win", None)
            if query and w_ is not None:
                try:
                    w_.q.set(query)
                except Exception:
                    log("Карта: не удалось задать поиск", exc=True)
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
                apply()
                return
        except Exception:
            pass
        try:
            self._map_win = kuper_map.open_map_window(self.root, self.t, BASE, log)
            apply()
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
        w.geometry("560x600+90+30")
        w.configure(bg=t["bg"])
        # панель кнопок закрепляем внизу окна ПЕРВОЙ — тогда она не обрезается при любом
        # масштабе экрана и размере шрифта
        bar = ttk.Frame(w, padding=(16, 8))
        bar.pack(side="bottom", fill="x")
        body = ttk.Frame(w, padding=16)
        body.pack(side="top", fill="both", expand=True)
        ttk.Label(body, text="Подключение к Google Таблицам",
                  style="Section.TLabel").pack(anchor="w")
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
        ttk.Radiobutton(body, text="Через WARP (только эта программа)", value="warp",
                        variable=mode).pack(anchor="w", pady=2)

        def do_warp():
            mode.set("warp")
            show("Настраиваю WARP…")

            def work():
                ok, msg = setup_warp()
                post(lambda: show(("✓ " if ok else "✗ ") + msg, ok))
            threading.Thread(target=work, daemon=True).start()

        ttk.Button(body, text="Настроить WARP", command=do_warp).pack(anchor="w", pady=(4, 0))

        # редкие настройки спрятаны, чтобы не мешать
        extra = ttk.Frame(body)
        ip_var = tk.StringVar(value=self.net_ip.get())
        ttk.Label(extra, text="Свой IP-адрес для sheets.googleapis.com:").pack(anchor="w", pady=(4, 2))
        ttk.Entry(extra, textvariable=ip_var, width=26).pack(anchor="w")

        def toggle_extra():
            if extra.winfo_ismapped():
                extra.pack_forget()
            else:
                extra.pack(fill="x", after=more)

        more = ttk.Button(body, text="Дополнительно ▾", command=toggle_extra)
        more.pack(anchor="w", pady=(8, 0))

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
        return c if re.match(r"^#[0-9a-fA-F]{6}$", c) else "#e05252"      # по умолчанию красный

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
            palette = ["#e05252", "#ff4d4d", "#c62828", "#8e2430", "#ff7b7b", "#ff6f91", "#e91e63", "#c026d3", "#ff7ad9", "#9c27b0", "#7e57c2", "#a78bfa", "#5c6bc0", "#3b82f6", "#1e88e5", "#29b6f6", "#00bcd4", "#14b8a6", "#00897b", "#22c55e", "#4ade80", "#8bc34a", "#c0ca33", "#facc15", "#ffb300", "#ff9800", "#f4711f", "#c08a3e", "#a67c52", "#8d6e63", "#7c6f64", "#b05a5a", "#ffffff", "#c9cdd6", "#b0b6c3", "#9ca3af", "#8a91a4", "#6b7280", "#4f5565", "#222222"]
            for i, c in enumerate(palette):
                tk.Button(body, bg=c, activebackground=c, width=4, height=1, relief="flat", bd=0,
                          command=lambda c=c: show(c)).grid(row=10 + i // 8, column=i % 8, padx=2, pady=2)
            row = ttk.Frame(body)
            row.grid(row=20, column=0, columnspan=8, sticky="ew", pady=(10, 0))
            ttk.Label(row, text="Свой цвет (#rrggbb):").pack(side="left")
            ent = ttk.Entry(row, textvariable=var, width=10)
            ent.pack(side="left", padx=(8, 0))
            err.grid(row=21, column=0, columnspan=8, sticky="w", pady=(4, 0))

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
            btns.grid(row=22, column=0, columnspan=8, sticky="e", pady=(12, 0))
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

    def _apply_density(self):
        """Плотный режим: меньше пустого места между блоками (стили и высота строк — в apply_theme)."""
        d = bool(UI.get("dense"))

        def g(w, **kw):
            try:
                w.grid_configure(**kw)
            except Exception:
                pass

        def cfg(w, **kw):
            try:
                w.configure(**kw)
            except Exception:
                pass
        g(self.mode_row, pady=(4, 0) if d else (10, 0))
        g(self.search_fr, pady=(3, 0) if d else (6, 0))
        g(self.banner, pady=(3, 0) if d else (6, 0))
        cfg(self.banner, padding=(8, 1) if d else (10, 4))
        cfg(self.filt_fr, padding=(8, 2, 8, 0) if d else (8, 6, 8, 0))
        g(self.pw, pady=(3, 0) if d else (8, 0))
        cfg(self.status.master, padding=(8, 3, 8, 0) if d else (8, 6, 8, 0))
        for e_ in (self.entry, self.entry_tk):
            g(e_, ipady=2 if d else 5)
        try:
            for w_ in self.filt_fr.winfo_children():
                if int(w_.grid_info().get("row", -1)) == 1:
                    g(w_, pady=(2, 0) if d else (6, 0))
        except Exception:
            pass

    def _addr_menu_popup(self, e):
        try:
            self._addr_menu.tk_popup(e.x_root, e.y_root)
        finally:
            self._addr_menu.grab_release()

    def _vac_row_menu(self, e):
        row = self.tree_vac.identify_row(e.y)
        if row:
            self.tree_vac.selection_set(row)          # выбираем строку под курсором, затем меню
            self.tree_vac.focus(row)
            self.root.update_idletasks()
        self._addr_menu_popup(e)

    def open_address_map(self, which):
        """Адрес выбранной вакансии — в 2ГИС или Яндекс.Картах (поиск по «город, адрес»)."""
        k = getattr(self, "_key", None) or {}
        addr = (k.get("адрес") or "").strip()
        city = (k.get("город") or "").strip()
        if not addr:
            self.set_status("Сначала выберите вакансию")
            return
        q = addr if (city and city.lower() in addr.lower()) else (f"{city}, {addr}" if city else addr)
        enc = urllib.parse.quote(q)
        url = (f"https://2gis.ru/search/{enc}" if which == "2gis" else f"https://yandex.ru/maps/?text={enc}")
        try:
            webbrowser.open(url)
            self.set_status(f"Открываю в {'2ГИС' if which == '2gis' else 'Яндекс.Картах'}: {q[:70]}")
        except Exception:
            log("Не удалось открыть карту", exc=True)
            self.set_status("Не удалось открыть браузер")

    def open_district_report(self):
        """Журнал -> «Где не определился район»: адреса без района и почему (по причинам)."""
        w = getattr(self, "_dist_win", None)
        try:
            if w is not None and w.winfo_exists():
                w.deiconify()
                w.lift()
                w._refill()
                return
        except Exception:
            pass
        t = self.t
        w = self._dist_win = tk.Toplevel(self.root)
        w.title("Где не определился район — " + APP_NAME)
        w.geometry("860x620+120+90")
        w.configure(bg=t["bg"])
        bar = ttk.Frame(w, padding=(10, 10, 10, 6))
        bar.pack(fill="x")
        fr = ttk.Frame(w, padding=(10, 0, 10, 10))
        fr.pack(fill="both", expand=True)
        text = tk.Text(fr, wrap="word", relief="flat", bd=0, bg=t["field"], fg=t["fg"],
                       font="App", padx=12, pady=10)
        sb = ttk.Scrollbar(fr, orient="vertical", command=text.yview)
        text.configure(yscrollcommand=sb.set, state="disabled")
        text.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")

        def build():
            try:
                items = self._geo_bulk_items()
            except Exception:
                log("Не удалось собрать список адресов для районов", exc=True)
                return "Не удалось собрать список — подробности в журнале."
            nodiv = cities_without_districts()
            groups = {"wait": [], "nofind": [], "nodistr": [], "partial": [], "nodiv": []}
            ok = 0
            for key, addr, city in items:
                res = _DISTRICTS.get(key)
                if isinstance(res, dict) and district_display(res):
                    ok += 1
                elif key.split("|", 1)[0] in nodiv:
                    groups["nodiv"].append((city, addr))
                elif not isinstance(res, dict):
                    groups["wait"].append((city, addr))
                elif res.get("p"):
                    groups["partial"].append((city, addr))
                elif res.get("loc"):
                    groups["nodistr"].append((city, addr))
                else:
                    groups["nofind"].append((city, addr))
            titles = (
                ("wait", "ЖДУТ ПРОВЕРКИ (ещё не проверялись или не было связи)"),
                ("partial", "ПРОВЕРЕНЫ НЕ ПОЛНОСТЬЮ (один из геокодеров не отвечал) — перепроверю сам через сутки"),
                ("nofind", "ГЕОКОДЕР НЕ НАШЁЛ АДРЕС (проверьте, как он записан в таблице)"),
                ("nodistr", "АДРЕС НАЙДЕН, НО В КАРТАХ У НЕГО НЕТ РАЙОНА (можно задать вручную)"),
                ("nodiv", "ГОРОД БЕЗ ДЕЛЕНИЯ НА РАЙОНЫ (так и должно быть)"))
            out = [f"Адресов: {len(items)} · район определён: {ok}", ""]
            for g, title in titles:
                lst = groups[g]
                if not lst:
                    continue
                out.append(f"{title}: {len(lst)}")
                by_city = {}
                for city, addr in lst:
                    by_city.setdefault(city or "—", []).append(addr)
                for city, addrs in sorted(by_city.items(), key=lambda x: -len(x[1])):
                    out.append(f"  {city} ({len(addrs)}):")
                    out += [f"    — {a}" for a in addrs[:25]]
                    if len(addrs) > 25:
                        out.append(f"    … и ещё {len(addrs) - 25}")
                out.append("")
            out.append("Свой район можно задать в файле districts_manual.txt (кнопка «Ручные районы»).")
            return "\n".join(out)

        def refill():
            text.configure(state="normal")
            text.delete("1.0", "end")
            text.insert("1.0", build())
            text.configure(state="disabled")
        w._refill = refill

        def recheck():
            n = 0
            for key, res in list(_DISTRICTS.items()):
                if isinstance(res, dict) and not (res.get("d") or res.get("s")) and not res.get("m"):
                    _DISTRICTS.pop(key, None)
                    n += 1
            save_districts()
            self._geo_bulk_start()
            self.set_status(f"Перепроверяю районы: сброшено «не найдено»: {n}")
            w.after(1500, refill)

        def manual():
            try:
                if not os.path.exists(MANUAL_DISTRICTS_FILE):
                    with open(MANUAL_DISTRICTS_FILE, "w", encoding="utf-8") as f:
                        f.write(MANUAL_TEMPLATE)
                os.startfile(MANUAL_DISTRICTS_FILE)
            except Exception:
                log("Не удалось открыть districts_manual.txt", exc=True)
                messagebox.showinfo("Ручные районы", "Файл: " + MANUAL_DISTRICTS_FILE, parent=w)

        def copy_all():
            w.clipboard_clear()
            w.clipboard_append(text.get("1.0", "end").strip())
        ttk.Button(bar, text="Обновить", style="Accent.TButton", command=refill).pack(side="left")
        ttk.Button(bar, text="Перепроверить сейчас", command=recheck).pack(side="left", padx=8)
        ttk.Button(bar, text="Ручные районы", command=manual).pack(side="left")
        ttk.Button(bar, text="Копировать", command=copy_all).pack(side="left", padx=8)
        refill()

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
                       font="App", padx=12, pady=10)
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
        ttk.Button(bar, text="Где нет района", command=self.open_district_report).pack(side="left")
        ttk.Button(bar, text="Диагностика сети", command=run_diag).pack(side="left")
        ttk.Button(bar, text="Копировать всё", command=copy_all).pack(side="left", padx=8)
        ttk.Button(bar, text="Открыть папку", command=open_folder).pack(side="left")
        ttk.Checkbutton(bar, text="Автопрокрутка", variable=follow).pack(side="left", padx=12)
        ttk.Label(bar, text="обновляется само", style="Muted.TLabel").pack(side="right")
        fr = ttk.Frame(w, padding=(10, 0, 10, 10))
        fr.pack(fill="both", expand=True)
        text = tk.Text(fr, wrap="none", relief="flat", bd=0, bg=t["field"], fg=t["fg"],
                       font="TkFixedFont", padx=8, pady=6)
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
        used_saved = False
        try:
            self._refresh_network()
            if not NET["effective"] and not HOST_OVERRIDES and not _GOOD_IPS:
                used_saved = load_saved_ips()
            if not NET["effective"] and not HOST_OVERRIDES and (not _GOOD_IPS
                                         or time.monotonic() - _LAST_PROBE > 900):
                self._progress("проверяю, какие адреса Google отвечают…")
                probe_google_ips()
                save_ips()
            if self.service is None:
                global LOGIN_HOOK
                LOGIN_HOOK = self._progress
                t_auth = time.monotonic()
                want, self._want_login = getattr(self, "_want_login", False), False
                self.service = get_service(interactive=want)
                scopes = getattr(_CREDS, "scopes", None) or []
                if not any("email" in str(x) for x in scopes):     # старый вход: почты в настройках не будет
                    self.root.after(0, self._ask_login)
                else:
                    self.root.after(0, self._close_login_prompt)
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
            if used_saved:                                # в фоне обновляем список рабочих адресов
                threading.Thread(target=lambda: (probe_google_ips(), save_ips()), daemon=True).start()
        except LoginNeeded as e:
            msg = str(e)
            log(msg)
            self.set_status(msg)
            self.root.after(0, self._ask_login)
            self.root.after(0, lambda: self._finish_load(msg))
            return
        except Exception as e:
            log(f"ОШИБКА ЗАГРУЗКИ: {e}", exc=True)
            _GOOD_IPS.clear()          # в следующий раз проверим адреса заново
            forget_saved_ips()
            if used_saved and not getattr(self, "_ips_retry", False):
                self._ips_retry = True                 # сохранённые адреса не подошли — один раз сразу повторяем с проверкой
                self.root.after(2500, lambda: self.reload(auto=True))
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
            txt = "⚙  Настройки ⚠" if bad else "⚙  Настройки"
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
                self._upd_due = time.monotonic() + 300
                bar = getattr(self, "_upd_bar", None)
                if self._update_ready and not (bar and bar.winfo_exists()):
                    self._ask_restart()             # плашку закрыли — напоминаем снова
                self.check_update()
                threading.Thread(target=update_extension, daemon=True).start()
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
        self._hide_warn()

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
        job_f = city_f = ""          # в Купере всё ищется одной строкой поиска
        words = self._query_words()
        self.rates = []
        self._cooper_points_refresh()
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
        self._cooper_rates_refresh()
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
        city = (k.get("др_город") or k.get("город") or "").strip()
        if not addr or not city:
            return None
        return (_geo_key(norm(city), norm(addr)), addr, city)

    def _nearby_text(self, k):
        """Пять ближайших других адресов этого раздела, по прямой."""
        me = self._district_of(k) or {}
        if me.get("lat") is None:
            return "нет координат этого адреса"
        sheets = set(MODES.get(self._mode(), {}).get("vacancies", []))
        own, near = norm(k.get("адрес", "")), {}
        for rec in self.records:
            if (rec["book"], rec["gid"]) not in sheets:
                continue
            other = _ev_entry(rec)[1]
            addr = norm(other.get("адрес", ""))
            if not addr or addr == own or addr in near:
                continue
            g = self._district_of(other) or {}
            if g.get("lat") is None:
                continue
            km = math.hypot(g["lat"] - me["lat"], (g["lon"] - me["lon"]) * math.cos(math.radians(me["lat"]))) * 111.2
            near[addr] = (km, other.get("тк", ""), other.get("адрес", ""))
        lines = [f"{km:.1f} км — ТК {tk}, {a}" for km, tk, a in sorted(near.values())[:int(self.near_count.get() or 5)]]
        return "\n".join(lines) or "других адресов с координатами нет"

    def _toggle_near(self):
        global NEED_COORDS
        NEED_COORDS = self.show_near.get()
        self._save_config()
        if NEED_COORDS:
            self._geo_bulk_start()                 # доискиваем координаты в фоне

    def report_error(self):
        """Собирает отчёт: копирует в буфер и сохраняет рядом с программой."""
        lines = [f"Отчёт об ошибке «Точно в срок» · программа {APP_VERSION}",
                 f"{time.strftime('%d.%m.%Y %H:%M')} · раздел {self._mode()} · таблицы {CURRENT_YEAR}"]
        k = self._key or {}
        if k:
            lines.append("Вакансия: " + " | ".join(str(k.get(f) or "") for f in ("тк", "адрес", "должность", "график")))
        try:
            with open(LOG_FILE, encoding="utf-8", errors="replace") as f:
                lines += ["", "Журнал (последние строки):"] + f.read().splitlines()[-60:]
        except OSError:
            lines.append("Журнал не прочитался")
        text = "\n".join(lines)
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        try:
            folder = os.path.join(BASE, "Отчёты об ошибках")
            os.makedirs(folder, exist_ok=True)
            with open(os.path.join(folder, time.strftime("%Y-%m-%d_%H-%M-%S.txt")), "w", encoding="utf-8-sig") as f:
                f.write(text)
        except OSError:
            log("Отчёт не сохранился в файл", exc=True)
        messagebox.showinfo("Отчёт готов", "Отчёт скопирован. Вставьте его (Ctrl+V) в сообщение разработчику "
                                           "и напишите, что пошло не так.", parent=self.root)

    def _install_from_extension(self):
        if self._update_ready:                   # есть скачанное обновление программы
            self.restart_app()

    def _close_login_prompt(self):
        box = getattr(self, "_login_box", None)
        if box is not None and box.winfo_exists():
            box.destroy()

    def _ask_login(self):
        """Просьба войти в Google — один раз за запуск; окно Google открывает только кнопка."""
        if getattr(self, "_login_asked", False):
            return
        self._login_asked = True
        box = self._login_box = ttk.Frame(self.root, padding=18, relief="solid", borderwidth=2)
        box.place(relx=0.5, rely=0.42, anchor="center", relwidth=0.86)
        ttk.Label(box, text="Войдите в аккаунт Google", font="AppKeyBold").pack()
        ttk.Label(box, text="Без входа вакансии не обновляются, а в настройках не видно почту.",
                  wraplength=360, justify="center").pack(pady=(6, 12))

        def enter():
            if self._loading:                    # дождаться конца загрузки и нажать ещё раз
                return
            self._close_login_prompt()
            _drop_token()
            self.service = None
            self._want_login = True
            self.reload()

        ttk.Button(box, text="Войти в Google", command=enter).pack(side="left", expand=True, fill="x", padx=(0, 4))
        ttk.Button(box, text="Позже", command=box.destroy).pack(side="left", expand=True, fill="x", padx=(4, 0))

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
        try:
            if apply_manual_districts(items):
                save_districts()
        except Exception:
            log("ОШИБКА ручных районов", exc=True)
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
            old = _DISTRICTS.get(key) or {}
            res.update({f: old[f] for f in ("d", "s", "np") if old.get(f) and not res.get(f)})   # найденное раньше не теряем
            res["cv"] = 1                                      # координаты уже искали
            _DISTRICTS[key] = res
            apply_manual_districts([(key, addr, city)])   # ручной район важнее карт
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
            geo_res = self._district_of(self._key)
            self._key["метро"] = metro_display(geo_res)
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
                    ent = _ev_entry(rec)
                    # и город из адреса («г.Магнитогорск», а в колонке «Челябинск»)
                    for c in (ent[2]["city"].strip(), norm(ent[1].get("др_город", ""))):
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

        def col_press(e):
            tree._before = [int(tree.column(c, "width")) for c in tree["columns"]]

        def col_release(e):
            cols = list(tree["columns"])
            now = [int(tree.column(c, "width")) for c in cols]
            if now != getattr(tree, "_before", now):
                save_size("colz:" + "|".join(cols), {c: w / char_px() for c, w in zip(cols, now)})

        tree.bind("<ButtonPress-1>", col_press, add="+")
        tree.bind("<ButtonRelease-1>", col_release, add="+")

        def fit_all(_e=None):
            try:
                cols = list(tree["columns"])
                mine = load_sizes().get("colz:" + "|".join(cols))
                if mine:
                    # под текущий шрифт, не уже заголовка; в широком окне растягиваются пропорционально
                    import tkinter.font as tkfont
                    bold, one = tkfont.nametofont("AppBold"), char_px()
                    shown = list(tree["displaycolumns"])
                    if shown == ["#all"]:
                        shown = cols
                    want = {c: max(int(mine.get(c, 8) * one), bold.measure(tree.heading(c, "text")) + 14)
                            for c in shown}
                    k = max(1.0, (tree.winfo_width() - 4) / max(1, sum(want.values())))
                    for c, w in want.items():
                        tree.column(c, width=int(w * k))
                    return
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
                    # Экстремально узкое окно: временно ужимаем и minwidth пропорционально,
                    # сохраняя читаемый минимум и не создавая огромную горизонтальную таблицу.
                    floor = 28
                    room = max(len(cols) * floor, avail)
                    extra = max(0, room - len(cols) * floor)
                    msum = max(1, sum(max(0, mins[c] - floor) for c in cols))
                    widths = {c: floor + extra * max(0, mins[c] - floor) / msum for c in cols}
                for c in cols:
                    tree.column(c, width=max(28, int(widths[c])))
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
        tree.bind("<Configure>", calm(tree, fit), add="+")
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
        m = PopupMenu(self.root, tearoff=0)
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
        self._coop_kind = ""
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
        self.f_metro.set("")
        self.f_sched.set("")
        self.query.set("")
        self.query_tk.set("")
        if self._mode() != "Купер":
            self.vacancies = []
            self.rates = []
            self.current_vac = None
            self.current_rate = None
            self._key = {}
            self.tree_rate.delete(*self.tree_rate.get_children())
            for lbl in self.key_labels.values():
                lbl.config(text="—")
            self._hide_warn()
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
        if re.sub(r"\D", "", self.query_tk.get() or ""):
            return                                # задан номер ТК — «похожие» запросы тут не нужны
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
            fixed, ch = fix_query_typos(src.split(), vocab)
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
            tk_d = re.sub(r"\D", "", self.query_tk.get() or "")
            if tk_d:
                self.set_status(f"ТК {tk_d}: вакансий не найдено. Проверьте номер и фильтры "
                                "(«Только актуальные», «Возраст», вкладка Онлайн/Оффлайн)")
                return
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
        tk_digits = re.sub(r"\D", "", self.query_tk.get() or "")      # номер ТК из поля слева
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
        metro_f = norm(self.f_metro.get() or "").strip()
        if metro_f.startswith("(") or not self.metro_filter_on.get():
            metro_f = ""
        sched_f = norm(self.f_sched.get() or "").strip()
        if sched_f.startswith("(") or not self.sched_filter_on.get():
            sched_f = ""
        if (not words and not job_f and not city_f and not svc_f and not age_on and not dist_typed
                and not metro_f and not sched_f
                and not tk_digits and not self._okey_tab()):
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
        tk_exact_mode = False
        if tk_digits:                             # есть ли ТК ровно с таким номером в этом режиме
            for rec_ in self.records:
                if ((rec_["book"], rec_["gid"]) in vac_sheets
                        and re.sub(r"\D", "", str(_ev_entry(rec_)[1].get("тк", ""))) == tk_digits):
                    tk_exact_mode = True
                    break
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
                tk_exact = False
                if tk_digits:                     # поле «ТК»: если такой ТК есть — только он; иначе номера, начинающиеся с цифр
                    tkn = re.sub(r"\D", "", str(k.get("тк", "")))
                    if tk_exact_mode:
                        if tkn != tk_digits:
                            continue
                    elif not tkn.startswith(tk_digits):
                        continue
                    tk_exact = tkn == tk_digits
                city = nn["city"]
                if restrict and restrict not in (city, norm(k.get("др_город", ""))):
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

                if sched_f and not sched_match(sched_f, k):
                    continue

                # фильтр по метро: станция есть среди ближайших к адресу
                if metro_f and not any(metro_f in norm(st.get("name", ""))
                                       for st in (dres or {}).get("m") or []):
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

                if k.get("др_город") and not any(w in norm(k["др_город"]) for w in words):
                    score -= 500000                     # адрес из другого города — ниже своих
                scored.append((score - 1000000 if gray else score + (2000000 if tk_exact else 0), rec))      # серые — всегда ниже актуальных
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
        if metro_f:
            fparts.append("метро")
        if sched_f:
            fparts.append("график")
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
        online = self._mode() == "Онлайн"
        if online and not text:      # в онлайн-листе уровни пишут в описании графика
            # без служебной части «Конкретный (см. следующий столбец) |»
            text = re.sub(r"[^|]*см\. следующий столбец\)\s*\|?", "", self._key.get("график", "")).strip()
        items = comment_level_items(text)
        items += [x for x in comment_level_extras(text, lvl) if x[0] not in [i[0] for i in items]]
        direct = comment_rate_items(text)
        lines = []
        if items and not (len(items) == 1 and items[0][0] == lvl):
            rec = rec or self.current_vac
            for L, hint in items:
                val, src = "", ""
                if rec is not None and L != lvl:
                    val, src = self._rate_for_level(rec, L)
                    val = clean_rate(val)
                if not val and rows and L <= 5 and not online:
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

    _OPT_KEYS = {"рядом", "обязан", "предупр", "дивизион", "район", "услуга", "тип_тк", "юрлицо", "чтс", "колво", "ур_комм", "возраст",
                "доход", "новое", "выплаты", "нп", "метро", "объявл"}

    def _reshow_key_rows(self):
        """После смены вкладки вернуть все строки карточки (в Купере часть была скрыта), пустыми."""
        gap = getattr(self, "_key_gap", 1)
        for key, lbl in self.key_labels.items():
            lbl.config(text="—")
            lbl.grid(pady=gap)
            self.key_titles[key].grid(pady=gap)
        self._hide_warn()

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
            parts.append(no_links(str(cr["text"])))
        pl = self._payout_text()
        if pl:
            parts.append(pl)
        self._clipboard("\n".join(parts))

    def _blink_closed(self, light=True):
        self._closed_bar.configure(bg="#c62f3b" if light else "#5c161c")
        self._closed_blink = self.root.after(550, self._blink_closed, not light)

    def _mark_closed(self, closed):
        if closed:
            self._closed_bar.grid()
            if self._closed_blink is None:
                self._blink_closed()
        else:
            self._closed_bar.grid_remove()
            if self._closed_blink is not None:
                self.root.after_cancel(self._closed_blink)
                self._closed_blink = None

    def _refresh_key_labels(self):
        cooper = self._mode() == "Купер"
        vac = getattr(self, "current_vac", None)
        closed = bool(not cooper and self._key and vac and not rec_active(vac))
        self._mark_closed(closed)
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
            if key == "предупр":
                val = ("; ".join(vacancy_warnings(self._key))
                       if self.warn_on.get() and self._key else "")
                lbl.config(foreground="#ff4d4d")
                self.key_titles[key].config(foreground="#ff4d4d")
            if key == "объявл":
                val = ad_title(self.ad_names.get(), self._key) if self._key else ""
                lbl.config(style="KeyWarn.TLabel" if val else "Key.TLabel")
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
            if key == "график" and self._key and self.current_vac is not None:
                val = self._with_break(val)
            if key == "рядом":
                val = self._nearby_text(self._key) if self._key and self.show_near.get() else ""
            if key == "обязан":
                table = {"Оффлайн": DUTIES, "Онлайн": DUTIES_ONLINE}.get(self._mode())
                val = duties(self._key.get("должность", ""), table) if self._key and table else ""
            if key == "нп":                  # город в адресе не тот, что в колонке «Город»
                bad = not cooper and bool(self._key and self._key.get("др_город"))
                lbl.config(foreground="#ff4d4d" if bad else "")
                self.key_titles[key].config(foreground="#ff4d4d" if bad else "")
            val = val if key in ("обязан", "рядом") else tidy_text(val)
            lbl.config(text=val if val else "—")
            # пустые необязательные строки прячем — остальное поднимается выше и влезает в окно
            if key in self._OPT_KEYS and not val and (self._key or key == "предупр"):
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
        limit_picker_age(rec, self._key)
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
            self._key["метро"] = metro_display(self._district_of(self._key))

        city = norm(self._key.get("город", ""))
        city_vars = [city] + [norm(a) for a in CITY_ALIASES.get(city, [])]
        # «Ленинградская область» — не город: ищем настоящий населённый пункт по адресу (Кингисепп…)
        extra_v, shown_loc = self._extra_city_variants(city, self._key.get("адрес", ""))
        city_vars += [x for x in extra_v if x not in city_vars]
        self._key["нп"] = (f"⚠ в адресе {self._key['др_город']}, а в колонке «Город» — {self._key.get('город', '')}!"
                           if self._key.get("др_город") else shown_loc)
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
            self.rates = matched or others   # тариф найден — чужие услуги не показываем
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
        # карточка остаётся там, куда её прокрутили: при смене вакансии наверх не прыгаем
        cv = self.key_scroll.canvas

        def keep_scroll(y=cv.canvasy(0)):
            box = cv.bbox("all")
            if box and box[3] > 0:
                cv.configure(scrollregion=box)
                cv.yview_moveto(y / box[3])
        self.root.after_idle(keep_scroll)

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
                      insertbackground=self.t["fg"], font="TkFixedFont", padx=10, pady=8)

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
        text = text or ""
        if self._mode() == "Купер":          # в других разделах номера директоров нужны для amoCRM
            text = no_contacts(text)
        if not text or not str(text).strip():
            self.set_status("Пусто")
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(str(text))
        self.root.update_idletasks()
        self.root.update()
        self.set_status("✓ Скопировано")

    def _with_break(self, graph):
        """Пометка о перерыве к графику (только для показа и копирования)."""
        g = (graph or "").strip().rstrip(" .;,") or "график работы обсуждается на собеседовании"
        return f"{g} (есть 1 час перерыва, он не оплачивается, сможете узнать подробности на собеседовании)"

    def copy(self, field):
        val = self._key.get(field, "")
        if field == "город":
            val = self._key.get("др_город") or val
        if field == "комментарий" and not (val or "").strip():
            val = COMMENT_FALLBACK
        if field == "доп_инфо" and not (val or "").strip() and self._key:
            val = self._info_fallback()
        if field == "выплаты" and (val or "").strip():
            val = "Выплаты: " + val.strip()
        if field == "график" and self._key:
            val = self._with_break(val)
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
        parts.append("График: " + self._with_break(g or 'график работы обсуждается на собеседовании'))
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
            parts.append(f"Город: {k.get('др_город') or k['город']}")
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
        parts.append("График: " + self._with_break(g or 'график работы обсуждается на собеседовании'))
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

    def _sync_rate_cards(self):
        try:
            self._draw_rate_cards()
        except Exception as e:          # не вышло — остаётся обычная таблица
            log(f"Карточки ставок: {e}")
            self.rate_cards.place_forget()
            return
        self.root.after(600, self._sync_rate_cards)

    def _draw_rate_cards(self):
        box, tree = self.rate_cards, self.tree_rate
        if self._mode() == "Купер":      # там длинный список тарифов, таблица удобнее
            box.grid_remove()
            for w in getattr(self, "_rate_hidden", []):
                w.grid()
            self._rate_hidden = []
            self._cards_sign = None
            return
        rows = [(i, tree.item(i, "values")) for i in tree.get_children()]
        width = box.master.winfo_width()
        if width != getattr(self, "_cards_width", width):      # окно ещё меняется
            self._cards_width = width
            return
        self._cards_width = width
        sign = (tuple(rows), width // 60, self.t["bg"], self.bottom.winfo_height() // 40)
        if sign != self._cards_sign:
            self._cards_sign = sign
            box.canvas.configure(bg=self.t["bg"])
            for w in box.inner.winfo_children():
                w.destroy()
            for iid, values in rows:
                sheet, svc, info = (list(map(str, values)) + ["", "", ""])[:3]
                card = ttk.Frame(box.inner, style="Card.TFrame", padding=(8, 3))
                card.pack(fill="x", pady=(0, 2))
                wrap = max(width - 60, 200)
                if str(iid).isdigit():
                    head = ttk.Frame(card)
                    head.pack(fill="x")
                    link = ttk.Label(head, text="Таблица ↗", cursor="hand2")
                    link.bind("<Button-1>", lambda e, i=iid: self._goto_rate(i))
                    link.pack(side="right")
                    ttk.Label(head, text=f"{sheet} · {svc}", font="AppBold", justify="left",
                              wraplength=max(wrap - 110, 160)).pack(side="left")
                ttk.Label(card, text=self._short_rate(info), wraplength=wrap,
                          justify="left").pack(anchor="w")
            box.canvas.yview_moveto(0)
            box.grid(row=0, column=0, sticky="nsew")
            box.update_idletasks()
        # таблицу и её полосы убираем, чтобы блок был ровно по высоте карточек
        hidden = getattr(self, "_rate_hidden", [])
        for w in box.master.grid_slaves():
            if w is not box:
                w.grid_remove()
                if w not in hidden:
                    hidden.append(w)
        self._rate_hidden = hidden
        need = box.inner.winfo_reqheight()
        # высота по содержимому; прокрутка — только если ставки заняли бы почти половину окна
        height = max(30, min(need, max(80, int(self.bottom.winfo_height() * 0.4))))   # ниже — ключевые поля
        if int(box.canvas.cget("height")) != height:
            box.canvas.configure(height=height)
        if need <= height:
            box.vsb.pack_forget()
        elif not box.vsb.winfo_ismapped():
            box.vsb.pack(side="right", fill="y", before=box.canvas)

    @staticmethod
    def _short_rate(info):
        """«… | 273 | 1ур_название | 314 | 2ур_название» -> «ГМ   1 ур: 273 · 2 ур: 314»."""
        import re
        pairs = re.findall(r"(\d+(?:[.,]\d+)?)\s*\|\s*(\d)\s*ур_", info)
        if len(pairs) < 2:
            return info
        parts = [p.strip() for p in info.split("|")]
        kind = next((p for p in parts if p.upper() in ("ГМ", "СМ", "МФ")), "")
        return (kind + "   " if kind else "") + "  ·  ".join(f"{n} ур: {v}" for v, n in pairs)

    def _goto_rate(self, iid):
        import webbrowser
        self.tree_rate.selection_set(iid)
        rec = self.current_rate = self.rates[int(iid)]
        if rec.get("book_id"):
            webbrowser.open(self._sheet_row_url(rec))
        else:
            self.open_rate()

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
        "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"
        "2j8RHLLYx7WT2K3/C44PFbE="
    )).decode("utf-8"), "kuper_map.py", "exec"), _km.__dict__)
    _sys.modules["kuper_map"] = _km
# <</KUPER_MAP>>


if __name__ == "__main__":
    log(f"=== Запуск sheets_search {APP_VERSION} ===")
    root = tk.Tk()
    started = time.perf_counter()
    App(root)
    smooth_tree_wheel(root)
    log(f"Запуск: окно построено за {time.perf_counter() - started:.1f} с")
    root.after(50, lambda: log(f"Запуск: окно отвечает через {time.perf_counter() - started:.1f} с"))
    root.mainloop()
