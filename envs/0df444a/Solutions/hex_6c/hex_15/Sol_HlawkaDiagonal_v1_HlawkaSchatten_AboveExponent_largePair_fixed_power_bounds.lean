-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePair_fixed_power_bounds
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T07:21:14.972776+00:00
-- url     : https://prove2.me/submissions/3c123bd8-4671-4c43-9dd2-c544defaaa1e

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
private theorem rational_power_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n d : ℕ) (hd : 0 < d) (h : a ^ n < b ^ d) : a ^ ((n : ℝ) / d) < b := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg ha _) hb (Nat.cast_pos.mpr hd)).mp
  rw [← Real.rpow_mul ha, div_mul_cancel₀ _ hd0, Real.rpow_natCast, Real.rpow_natCast]
  exact h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The fixed power bounds used for the complementary coordinate. -/
theorem solution :
    (7 / 10 : ℝ) ^ (27 / 10 : ℝ) < 2 / 5 ∧
      (3 / 10 : ℝ) ^ (27 / 10 : ℝ) < 1 / 25 ∧
      (3 / 10 : ℝ) ^ (13 / 4 : ℝ) < 1 / 50 := by
  constructor
  · exact rational_power_lt (by norm_num) (by norm_num) 27 10 (by decide) (by norm_num)
  constructor
  · exact rational_power_lt (by norm_num) (by norm_num) 27 10 (by decide) (by norm_num)
  · exact rational_power_lt (by norm_num) (by norm_num) 13 4 (by decide) (by norm_num)
