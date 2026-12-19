-- Prove2me | solution 1 for AutobidInapprox.lemma43_average_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:39:17.026696+00:00
-- url     : https://prove2.me/submissions/6443f222-8468-487f-afb4-6d3b3f31cec5

import Mathlib

noncomputable section

theorem solution (T : ℕ) (hT : 1 ≤ T) (σ M K β : ℝ) (hσ : 0 ≤ σ) (hK : 0 < K)
    (V P mbar : ℕ → ℝ)
    (hV : ∀ t ∈ Finset.Icc 1 T, V t ≤ M * σ + K)
    (hP : ∀ t ∈ Finset.Icc 1 T, K * mbar t ≤ P t)
    (hros : ∑ t ∈ Finset.Icc 1 T, P t ≤ ∑ t ∈ Finset.Icc 1 T, V t + σ * β * T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, mbar t ≤ M * σ / K + 1 + β * σ / K ∧
      (β ≤ M → (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, mbar t ≤ 1 + 2 * M * σ / K) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hcardT : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  have hVs : ∑ t ∈ Finset.Icc 1 T, V t ≤ T * (M * σ + K) := by
    calc ∑ t ∈ Finset.Icc 1 T, V t ≤ ∑ t ∈ Finset.Icc 1 T, (M * σ + K) := Finset.sum_le_sum hV
      _ = T * (M * σ + K) := by rw [Finset.sum_const, nsmul_eq_mul, hcardT]
  have hPs : K * ∑ t ∈ Finset.Icc 1 T, mbar t ≤ ∑ t ∈ Finset.Icc 1 T, P t := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hP
  have htot : K * ∑ t ∈ Finset.Icc 1 T, mbar t ≤ T * (M * σ + K + σ * β) := by
    nlinarith
  have h1 : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, mbar t ≤ M * σ / K + 1 + β * σ / K := by
    have e : M * σ / K + 1 + β * σ / K = (M * σ + K + σ * β) / K := by field_simp
    rw [e, one_div, ← div_eq_inv_mul, div_le_div_iff₀ hTpos hK]
    nlinarith
  refine ⟨h1, fun hβ => h1.trans ?_⟩
  have : β * σ / K ≤ M * σ / K := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβ hσ) hK.le
  have e2 : 1 + 2 * M * σ / K = M * σ / K + 1 + M * σ / K := by ring
  linarith
