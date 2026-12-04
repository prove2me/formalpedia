-- Prove2me | solution 2 for LefebvreLemmas.ineq_sum_inv_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:49:23.450479+00:00
-- url     : https://prove2.me/submissions/bacb5016-13ca-4687-aae1-32c93bb678f7

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k ≤ 2 * Real.sqrt n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have key : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      set s := Real.sqrt (m : ℝ) with hs
      set t := Real.sqrt ((m + 1 : ℕ) : ℝ) with ht
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hs2 : s ^ 2 = m := Real.sq_sqrt (by positivity)
      have ht2 : t ^ 2 = (m : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      rw [div_le_iff₀ ht0]
      nlinarith [sq_nonneg (s - t)]
    linarith
