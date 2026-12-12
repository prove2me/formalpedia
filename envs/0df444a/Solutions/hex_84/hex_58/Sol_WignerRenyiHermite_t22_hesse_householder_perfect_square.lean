-- Prove2me | solution 1 for WignerRenyiHermite.t22_hesse_householder_perfect_square
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:26:10.140022+00:00
-- url     : https://prove2.me/submissions/f0039619-2135-4d08-a73f-ec42b5b3a355

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (c : Int) :
    4 * (48 + 16 * c + 8 * (2 * c ^ 2 - 1)) = 16 * (2 * c + 1) ^ 2 + 144 := by ring
