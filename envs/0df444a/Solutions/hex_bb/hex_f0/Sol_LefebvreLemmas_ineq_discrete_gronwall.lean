-- Prove2me | solution 1 for LefebvreLemmas.ineq_discrete_gronwall
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:44:43.216687+00:00
-- url     : https://prove2.me/submissions/b49858bd-9747-4d4a-b7eb-c861a1c47a55

import Mathlib
set_option autoImplicit false
theorem solution (u a : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ n, u (n + 1) ≤ (1 + a n) * u n) (n : ℕ) :
    u n ≤ u 0 * Real.exp (∑ k ∈ Finset.range n, a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Real.exp_add]
    calc
      u (n+1) ≤ (1 + a n) * u n := h n
      _ ≤ Real.exp (a n) * u n := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a n)]) (hu n)
      _ ≤ Real.exp (a n) * (u 0 * Real.exp (∑ k ∈ Finset.range n, a k)) := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by ring
