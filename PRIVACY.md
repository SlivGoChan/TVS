# Privacy Policy / Политика конфиденциальности

**App:** «Точно в срок» (desktop application, internal use)
**Developer / contact:** SlivGoChan — via the issues page of this repository (https://github.com/SlivGoChan/TVS) or the support e-mail shown on the Google consent screen.

## English

**What the app does.** It is a desktop program that lets a small team search vacancy and rate information stored in Google Sheets.

**Google user data.** The app asks for one permission only: **read-only access to Google Sheets** (`https://www.googleapis.com/auth/spreadsheets.readonly`). It reads the spreadsheets that the signed-in user already has access to, only to display their contents inside the program. It never writes, edits or deletes anything in Google Sheets and never accesses Gmail, Drive files, contacts or any other Google data.

**Storage.** The sign-in token and a local copy of the spreadsheet data are stored only on the user's own computer, in the program's folder. The developer does not receive, collect or store any of it. No analytics or advertising tools are used.

**Sharing.** The app does not sell or share Google user data with anyone. To work, it connects to: Google APIs (sign-in and Sheets), OpenStreetMap services (Nominatim, Photon, map tiles) — street addresses from the sheets are sent there only to find a district/coordinates — and GitHub (to download signed program updates).

**Deleting data.** Delete the program's folder (token and cache files) and revoke access at https://myaccount.google.com/permissions.

## Русский

**Что делает программа.** Настольная программа для небольшой команды: поиск вакансий и ставок, которые хранятся в Google Таблицах.

**Данные Google.** Запрашивается только одно разрешение — **чтение Google Таблиц** (`spreadsheets.readonly`). Программа читает таблицы, к которым у вошедшего пользователя уже есть доступ, и только показывает их содержимое. Она ничего не записывает, не изменяет и не удаляет, не обращается к почте, Диску, контактам и другим данным.

**Хранение.** Токен входа и локальная копия данных таблиц хранятся только на компьютере пользователя, в папке программы. Разработчик ничего из этого не получает и не хранит. Аналитика и реклама не используются.

**Передача.** Данные Google никому не продаются и не передаются. Для работы программа обращается к: API Google (вход и Таблицы), сервисам OpenStreetMap (определение района/координат по адресу и плитки карты) и GitHub (загрузка подписанных обновлений).

**Удаление данных.** Удалите папку программы (файлы токена и кэша) и отзовите доступ на странице https://myaccount.google.com/permissions.
