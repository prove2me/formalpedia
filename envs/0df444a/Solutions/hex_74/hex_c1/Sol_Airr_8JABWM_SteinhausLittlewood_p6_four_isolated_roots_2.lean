-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.p6_four_isolated_roots
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:16:14.045813+00:00
-- url     : https://prove2.me/submissions/49f3dec5-473d-4ad2-bff2-d7f0a71a3af5

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    P6rat (-62) 100 > 0 ∧ P6rat (-61) 100 < 0 ∧
    P6rat (-39) 100 < 0 ∧ P6rat (-38) 100 > 0 ∧
    P6rat 166 100 > 0   ∧ P6rat 167 100 < 0   ∧
    P6rat 360 100 < 0   ∧ P6rat 361 100 > 0 := by
  decide
