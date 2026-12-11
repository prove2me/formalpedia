-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.regime3_endpoint_covers_068
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:10:45.925339+00:00
-- url     : https://prove2.me/submissions/e045ab90-73f3-4dd9-ba8b-a219f05c6701

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution : (8246 : Int) * 8246 < 68000000 := by norm_num
