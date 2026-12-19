-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rpow_natFraction_pow
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:55:49.406734+00:00
-- url     : https://prove2.me/submissions/d75b1042-526b-4cc0-a01e-1b0947494a13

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
/-- Raising a nonnegative rational power to its positive denominator. -/
theorem solution {x : ℝ} (hx : 0 ≤ x) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (x ^ ((m : ℝ) / (n : ℝ))) ^ n = x ^ m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.rpow_natCast (x ^ ((m : ℝ) / (n : ℝ))) n, ← Real.rpow_mul hx,
    div_mul_cancel₀ _ hn', Real.rpow_natCast]
