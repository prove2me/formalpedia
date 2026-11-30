-- Prove2me | solution 1 for Auto.fourScale_rpow_sqrt_cancel
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:05.338162+00:00
-- url     : https://prove2.me/submissions/7e9e5a29-1b63-4726-993a-50b997563418

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(c : ℂ) (g : ℝ)
    (hg : 0 ≤ g) (hzero : g = 0 → c = 0) :
    (c * ((g ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) = c := by
  rcases eq_or_lt_of_le hg with h0 | h0
  · subst h0; simp [hzero rfl]
  · rw [mul_assoc, ← Complex.ofReal_mul]
    have : g ^ (-(1 / 2 : ℝ)) * Real.sqrt g = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]; norm_num
    rw [this]; simp
