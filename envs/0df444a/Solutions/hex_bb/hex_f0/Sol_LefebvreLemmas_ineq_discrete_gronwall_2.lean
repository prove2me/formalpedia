-- Prove2me | solution 2 for LefebvreLemmas.ineq_discrete_gronwall
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:56.889531+00:00
-- url     : https://prove2.me/submissions/8332ba0b-8933-4a5b-8ba9-80ee4e2f6765

import Mathlib

set_option autoImplicit false

theorem solution (u a : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ n, u (n + 1) ≤ (1 + a n) * u n) (n : ℕ) :
    u n ≤ u 0 * Real.exp (∑ k ∈ Finset.range n, a k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Real.exp_add]
    have h1 : (1 + a m) * u m ≤ Real.exp (a m) * u m :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a m)]) (hu m)
    have h2 : Real.exp (a m) * u m ≤
        Real.exp (a m) * (u 0 * Real.exp (∑ k ∈ Finset.range m, a k)) :=
      mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
    calc u (m + 1) ≤ (1 + a m) * u m := h m
      _ ≤ Real.exp (a m) * (u 0 * Real.exp (∑ k ∈ Finset.range m, a k)) := h1.trans h2
      _ = u 0 * (Real.exp (∑ k ∈ Finset.range m, a k) * Real.exp (a m)) := by ring
