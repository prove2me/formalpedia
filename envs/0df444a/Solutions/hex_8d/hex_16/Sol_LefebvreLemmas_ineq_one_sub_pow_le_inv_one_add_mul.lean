-- Prove2me | solution 1 for LefebvreLemmas.ineq_one_sub_pow_le_inv_one_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:18.49195+00:00
-- url     : https://prove2.me/submissions/8f6be97d-661d-4a86-a97e-1d6f1b96be1f

import Mathlib
set_option autoImplicit false
theorem solution (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ 1 / (1 + n * x) := by
  have hb := one_add_mul_le_pow (show -2 ≤ x by linarith) n
  apply (le_div_iff₀ (by positivity)).2
  calc
    (1 - x) ^ n * (1 + n * x) ≤ (1 - x) ^ n * (1 + x) ^ n := mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _)
    _ = ((1 - x) * (1 + x)) ^ n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])
