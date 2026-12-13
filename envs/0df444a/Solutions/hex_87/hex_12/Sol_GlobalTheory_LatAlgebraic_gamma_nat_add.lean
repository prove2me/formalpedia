-- Prove2me | solution 1 for GlobalTheory.LatAlgebraic.gamma_nat_add
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:23:15.739577+00:00
-- url     : https://prove2.me/submissions/30605394-f380-48f9-a530-8ed1da2c9b31

import Mathlib

theorem solution (k n : ℕ) (hk : 1 ≤ k) :
    Real.Gamma ((k : ℝ) + n) = ((k - 1).factorial : ℝ) * ∏ j ∈ Finset.range n, ((k : ℝ) + j) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  induction n with
  | zero =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, Finset.range_zero,
      Finset.prod_empty, mul_one, Nat.add_sub_cancel]
    exact Real.Gamma_nat_eq_factorial a
  | succ m ih =>
    have hne : ((a + 1 : ℕ) : ℝ) + m ≠ 0 := by positivity
    have h1 : ((a + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) = (((a + 1 : ℕ) : ℝ) + m) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one hne, ih, Finset.prod_range_succ]
    ring
