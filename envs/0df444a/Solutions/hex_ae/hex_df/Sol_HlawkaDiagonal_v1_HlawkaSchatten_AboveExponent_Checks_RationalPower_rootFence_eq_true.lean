-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rootFence_eq_true
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:55:50.286193+00:00
-- url     : https://prove2.me/submissions/912f62c2-40ec-49cd-a50f-4b1970491bd7

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
@[simp] theorem solution (I : RatBounds) (m n : ℕ) (L U : ℚ) :
    rootFence I m n L U = true ↔
      Valid I ∧ 0 ≤ I.lo ∧ 0 < n ∧ 0 ≤ L ∧ L ≤ U ∧
        L ^ n ≤ I.lo ^ m ∧ I.hi ^ m ≤ U ^ n := by
  simp only [rootFence, Valid, decide_eq_true_eq]
