#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(readlink -f "$0")")"
case "${1:-}" in --demo|--no-root) exec python3 warden.py "$@" ;; esac
if [ "$(id -u)" -eq 0 ]; then exec python3 warden.py "$@"; fi
if command -v sudo >/dev/null; then exec sudo -E python3 warden.py "$@"; fi
exec python3 warden.py "$@"
