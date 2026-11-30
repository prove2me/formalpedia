-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.crossing_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:35:51.446053+00:00
-- url     : https://prove2.me/submissions/bb86aeea-f0d8-41e1-80c1-ad105029fcd7

import Mathlib

theorem solution (n : ℕ) (hn : 1 ≤ n) (lam C : ℝ) (hlam : 0 < lam) (h1 : lam ≤ C)
    (h2 : C ≤ 5 * lam / 4) :
    4 * C / 5 ≤ lam ∧ lam < 4 * (4 * C / 5) / 3 ∧
      lam / (4 * C / 5) + (1 / 2 : ℝ) ^ Nat.clog 2 (16 * n) * ((n : ℝ) - 1) < 3 / 2 := by
  have hC : 0 < C := lt_of_lt_of_le hlam h1
  have hL : 0 < 4 * C / 5 := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  have hpow : ((16 * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (16 * n) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  push_cast at hpow
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : lam / (4 * C / 5) < 4 / 3 := by
    rw [div_lt_iff₀ hL]; linarith
  have h2t : 0 < (2 : ℝ) ^ Nat.clog 2 (16 * n) := by positivity
  have hr : (1 / 2 : ℝ) ^ Nat.clog 2 (16 * n) * ((n : ℝ) - 1) < 1 / 16 := by
    rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_lt_iff₀ h2t]
    nlinarith
  linarith
