-- Prove2me | solution 2 for LefebvreLemmas.ineq_sum_inv_sq_le_two_sub
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:49:14.56756+00:00
-- url     : https://prove2.me/submissions/e9a50b79-2be5-4098-89bd-ecd30bad9ee3

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have key : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
