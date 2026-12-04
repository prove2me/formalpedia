-- Prove2me | solution 2 for LefebvreLemmas.ineq_sum_inv_sqrt_ge
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:49:20.594182+00:00
-- url     : https://prove2.me/submissions/6aa23066-5b8d-4f3e-b8a3-a936c47c0761

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    2 * (Real.sqrt ((n : ℝ) + 1) - 1) ≤ ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have key : 2 * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) - 2 * Real.sqrt ((m : ℝ) + 1) ≤
        1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      set t := Real.sqrt ((m : ℝ) + 1) with ht
      set u := Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) with hu
      have e : Real.sqrt ((m + 1 : ℕ) : ℝ) = t := by rw [ht]; push_cast; rfl
      rw [e]
      have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have ht2 : t ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hu2 : u ^ 2 = (m : ℝ) + 2 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      rw [le_div_iff₀ ht0]
      nlinarith [sq_nonneg (u - t)]
    linarith
