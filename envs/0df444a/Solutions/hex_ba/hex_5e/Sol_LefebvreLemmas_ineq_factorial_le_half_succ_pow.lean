-- Prove2me | solution 1 for LefebvreLemmas.ineq_factorial_le_half_succ_pow
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:01.397605+00:00
-- url     : https://prove2.me/submissions/5a74793d-42ac-4ebd-874a-7f22aa4fe828

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) : (n.factorial : ℝ) ≤ (((n : ℝ) + 1) / 2) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((m : ℝ) + 1) by
      have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith) (m + 1)
    have e1 : ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 1 := by push_cast; field_simp
    rw [e1] at hb
    have e2 : (((m + 1 : ℕ) : ℝ) + 1) / 2 = (1 + 1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / 2) := by
      push_cast; field_simp
    rw [Nat.factorial_succ, Nat.cast_mul, e2, mul_pow, pow_succ (((m : ℝ) + 1) / 2)]
    have hX : 0 ≤ (((m : ℝ) + 1) / 2) ^ m * (((m : ℝ) + 1) / 2) := by positivity
    have h3 : ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) / 2) ^ m := by
      push_cast; exact mul_le_mul_of_nonneg_left ih hm.le
    nlinarith [mul_le_mul_of_nonneg_right hb hX]
