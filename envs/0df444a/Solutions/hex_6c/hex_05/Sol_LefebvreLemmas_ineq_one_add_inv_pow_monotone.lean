-- Prove2me | solution 1 for LefebvreLemmas.ineq_one_add_inv_pow_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:59.473577+00:00
-- url     : https://prove2.me/submissions/d930d182-7698-44b6-9afd-77989b256266

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n ≤ (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -1 / ((n : ℝ) + 1) ^ 2 by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; nlinarith) (n + 1)
  have e1 : 1 + 1 / ((n : ℝ) + 1) = (1 + -1 / ((n : ℝ) + 1) ^ 2) * (1 + 1 / (n : ℝ)) := by
    field_simp
    ring
  have e2 : (1 + 1 / (n : ℝ)) ^ n = ((n : ℝ) / ((n : ℝ) + 1)) * (1 + 1 / (n : ℝ)) ^ (n + 1) := by
    rw [pow_succ]
    field_simp
  rw [e1, mul_pow, e2]
  have hlow : (n : ℝ) / ((n : ℝ) + 1) ≤ (1 + -1 / ((n : ℝ) + 1) ^ 2) ^ (n + 1) := by
    refine le_trans (le_of_eq ?_) hb
    push_cast
    field_simp
    ring
  exact mul_le_mul_of_nonneg_right hlow (by positivity)
