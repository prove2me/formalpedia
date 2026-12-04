-- Prove2me | solution 1 for LefebvreLemmas.ineq_harmonic_tail_ge_half
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:03.257023+00:00
-- url     : https://prove2.me/submissions/6aa2ac1a-9382-4906-8cb7-3b0ea6bf9fd0

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (n + 1) (2 * n), 1 / (k : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∀ k ∈ Finset.Icc (n + 1) (2 * n), 1 / (2 * (n : ℝ)) ≤ 1 / (k : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hk2 : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk.2
    exact one_div_le_one_div_of_le (by linarith) hk2
  have hc := Finset.card_nsmul_le_sum _ _ _ h
  rw [Nat.card_Icc, nsmul_eq_mul] at hc
  have e : ((2 * n + 1 - (n + 1) : ℕ) : ℝ) = n := by
    rw [show 2 * n + 1 - (n + 1) = n by omega]
  rw [e] at hc
  have e2 : (n : ℝ) * (1 / (2 * n)) = 1 / 2 := by field_simp
  linarith
