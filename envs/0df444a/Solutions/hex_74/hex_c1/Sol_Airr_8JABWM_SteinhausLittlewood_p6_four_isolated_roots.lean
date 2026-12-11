-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.p6_four_isolated_roots
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:15:14.476314+00:00
-- url     : https://prove2.me/submissions/a980f3de-6075-423c-81e1-776eab0fcb00

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    P6rat (-62) 100 > 0 ∧ P6rat (-61) 100 < 0 ∧
    P6rat (-39) 100 < 0 ∧ P6rat (-38) 100 > 0 ∧
    P6rat 166 100 > 0   ∧ P6rat 167 100 < 0   ∧
    P6rat 360 100 < 0   ∧ P6rat 361 100 > 0 := by
  unfold P6rat
  norm_num
