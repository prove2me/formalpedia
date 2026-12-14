-- Prove2me | solution 1 for RandomizedPF.lemma_5_exp_tail
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:18.762212+00:00
-- url     : https://prove2.me/submissions/f5d16071-13e7-4ea8-a55a-c443e345b5f3

import Mathlib

open scoped Nat

theorem solution (x : ℂ) (κ : ℕ) :
    ‖∑' j : ℕ, x ^ (j + κ) / ((j + κ)! : ℂ)‖ ≤ ‖x‖ ^ κ / (κ ! : ℝ) * Real.exp ‖x‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine tsum_of_norm_bounded
    ((NormedSpace.expSeries_div_hasSum_exp ‖x‖).mul_left (‖x‖ ^ κ / (κ ! : ℝ))) ?_
  intro j
  rw [norm_div, norm_pow, Complex.norm_natCast, Nat.add_comm j κ, pow_add, div_mul_div_comm]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (κ + j))
    (Nat.factorial_mul_factorial_dvd_factorial_add κ j)
