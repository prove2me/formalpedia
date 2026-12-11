-- Prove2me | solution 1 for FiniteFreeAnticommutator.d4_O4_vs_U4_nonproportional_splitting
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:40:41.51065+00:00
-- url     : https://prove2.me/submissions/25391fe8-c75f-42ec-9371-59776f417a5d

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution :
    6 * (-10 : Int) = 5 * (-12) ∧
    6 * (10 : Int) = 5 * 12 ∧
    3 * (2 : Int) = 2 * 3 ∧
    6 * (2 : Int) ≠ 5 * 3 := by norm_num
