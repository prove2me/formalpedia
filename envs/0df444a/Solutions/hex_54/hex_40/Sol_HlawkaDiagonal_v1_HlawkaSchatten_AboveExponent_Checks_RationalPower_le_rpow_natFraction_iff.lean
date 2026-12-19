-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.le_rpow_natFraction_iff
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:56:33.095974+00:00
-- url     : https://prove2.me/submissions/2b7f40b8-6e12-4efb-8a66-6e45954a83c6

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Theorems.hex_87.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rpow_natFraction_pow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
/-- Lower rational-power comparison with the same nonnegative-base guards. -/
theorem solution {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {m n : ℕ} (hn : 0 < n) :
    y ≤ x ^ ((m : ℝ) / (n : ℝ)) ↔ y ^ n ≤ x ^ m := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_iff hy (Real.rpow_nonneg hx ((m : ℝ) / (n : ℝ))) hn'
  rw [Real.rpow_natCast, Real.rpow_natCast, rpow_natFraction_pow hx m hn] at h
  exact h.symm
