-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.regime3_all_real_y_in_interval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:11:17.803419+00:00
-- url     : https://prove2.me/submissions/8a157294-6345-4b1c-a8de-cf6cabf5fb7f

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution : checkRegime3Grid 100 8246 10000 = true := by decide +kernel
