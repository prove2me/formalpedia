-- Prove2me | solution 1 for WignerRenyiHermite.t23_hesse_householder_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:25:39.25641+00:00
-- url     : https://prove2.me/submissions/0c70c412-f6c7-46bc-a4a8-987e0b67eaf4

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (c : Int) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    144 ≤ 16 * (2 * c + 1) ^ 2 + 144 ∧
    16 * (2 * c + 1) ^ 2 + 144 ≤ 288 := by constructor <;> nlinarith
