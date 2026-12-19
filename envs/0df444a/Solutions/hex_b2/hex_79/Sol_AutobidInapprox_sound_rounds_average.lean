-- Prove2me | solution 1 for AutobidInapprox.sound_rounds_average
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:39:13.607169+00:00
-- url     : https://prove2.me/submissions/53fc3811-2f00-4671-ae21-d0ca729e7e9d

import Mathlib

theorem solution (T d : ℕ) (hT : 1 ≤ T) (Ts : Finset ℕ) (hit : ℕ → ℝ)
    (nC OPT lam : ℝ) (hnC : 0 ≤ nC) (hlam : 0 < lam)
    (hsound : ∀ t ∈ Ts, hit t ≤ OPT) (hcard : (Ts.card : ℝ) ≤ T)
    (hTs : (T : ℝ) * (1 - 2 * d / lam) ≤ Ts.card) :
    (1 - (Ts.card : ℝ) / T) * nC + (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t ≤
      2 * d * nC / lam + max OPT 0 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set n := (Ts.card : ℝ)
  have h1 : (1 - n / T) * nC ≤ 2 * d * nC / lam := by
    have : 1 - n / T ≤ 2 * d / lam := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hT0]; linarith
    calc (1 - n / T) * nC ≤ 2 * d / lam * nC := mul_le_mul_of_nonneg_right this hnC
      _ = 2 * d * nC / lam := by ring
  have h2 : ∑ t ∈ Ts, hit t ≤ n * max OPT 0 := by
    calc ∑ t ∈ Ts, hit t ≤ ∑ t ∈ Ts, max OPT 0 :=
          Finset.sum_le_sum fun t ht => (hsound t ht).trans (le_max_left _ _)
      _ = n * max OPT 0 := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t ≤ max OPT 0 := by
    rw [one_div, inv_mul_le_iff₀ hT0]
    exact h2.trans (mul_le_mul_of_nonneg_right hcard (le_max_right _ _))
  linarith
