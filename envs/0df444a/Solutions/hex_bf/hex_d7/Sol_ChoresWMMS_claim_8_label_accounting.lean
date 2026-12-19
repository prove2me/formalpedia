-- Prove2me | solution 1 for ChoresWMMS.claim_8_label_accounting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:20:41.314482+00:00
-- url     : https://prove2.me/submissions/1f87a56c-7c72-4755-a08f-88979e2c63df

import Mathlib

open Finset in
theorem solution :
    (∀ (S : Finset ℕ) (c : ℕ → ℝ) (w : ℝ), (∀ e ∈ S, c e ≤ w) →
      0 ≤ (S.card : ℝ) * w - ∑ e ∈ S, c e) ∧
    (∀ (i : ℕ) (Z₁ Z₂ Y : ℕ → ℝ) (K₁ K₂ : ℝ), K₁ = ∑ j ∈ Ico 1 i, Z₁ j →
      K₂ ≤ ∑ j ∈ Ico 1 i, Z₂ j → (∀ j ∈ Ico 1 i, Z₁ j + Z₂ j ≤ Y j) →
      K₁ + K₂ ≤ ∑ j ∈ Ico 1 i, Y j) ∧
    (∀ (R : ℕ) (W : ℕ → ℝ) (G Λ K Ysum : ℝ), 1 ≤ R → (∀ s, 0 ≤ W s) →
      G ≤ ∑ s ∈ Icc 1 R, W s → Λ < W 1 + ∑ s ∈ Icc 2 R, 2 * W s → K ≤ Ysum →
      G + Λ + K - Ysum < ∑ s ∈ Icc 1 R, 3 * W s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S c w hc
    have : ∑ e ∈ S, c e ≤ ∑ _e ∈ S, w := sum_le_sum hc
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  · intro i Z₁ Z₂ Y K₁ K₂ h1 h2 hY
    have := sum_le_sum hY
    rw [sum_add_distrib] at this
    linarith
  · intro R W G Λ K Ysum hR hW hG hΛ hK
    have e1 : ∑ s ∈ Icc 1 R, W s = W 1 + ∑ s ∈ Icc 2 R, W s := by
      rw [← Finset.add_sum_Ioc_eq_sum_Icc hR]
      rfl
    have e3 : ∑ s ∈ Icc 1 R, 3 * W s = 3 * W 1 + ∑ s ∈ Icc 2 R, 3 * W s := by
      rw [← Finset.add_sum_Ioc_eq_sum_Icc hR]
      rfl
    have e2 : ∑ s ∈ Icc 2 R, 2 * W s = 2 * ∑ s ∈ Icc 2 R, W s := by rw [mul_sum]
    have e4 : ∑ s ∈ Icc 2 R, 3 * W s = 3 * ∑ s ∈ Icc 2 R, W s := by rw [mul_sum]
    have := hW 1
    rw [e3, e4]
    rw [e1] at hG
    rw [e2] at hΛ
    linarith
