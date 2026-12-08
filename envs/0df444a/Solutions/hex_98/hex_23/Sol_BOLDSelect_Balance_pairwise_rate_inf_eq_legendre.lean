-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_rate_inf_eq_legendre
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:08:19.289336+00:00
-- url     : https://prove2.me/submissions/bc33ed61-e6d9-4f33-bec9-69931ffe4db7

import Theorems.hex_16.hex_43.Thm_BOLDSelect_Balance_pairwise_rate_min_at_balanced_tilt
import Theorems.hex_a9.hex_27.Thm_BOLDSelect_Balance_cgf_deriv_strictMonoOn

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma mi_mean (F : Measure ℝ) [IsProbabilityMeasure F] (m : ℝ) (hm : ∫ t, t ∂F = m)
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id F)) : deriv (cgf id F) 0 = m := by
  rw [deriv_cgf_zero h0]
  simpa using hm

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁]
    [IsProbabilityMeasure F₂] (μ₁ μ₂ : ℝ) (hm₁ : ∫ t, t ∂F₁ = μ₁) (hm₂ : ∫ t, t ∂F₂ = μ₂)
    (h0₁ : (0 : ℝ) ∈ interior (integrableExpSet id F₁))
    (h0₂ : (0 : ℝ) ∈ interior (integrableExpSet id F₂))
    (hnd₁ : ∀ c : ℝ, F₁ {c}ᶜ ≠ 0) (hnd₂ : ∀ c : ℝ, F₂ {c}ᶜ ≠ 0) (l₁ l₂ u : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id F₁)) (hl₂ : l₂ ∈ interior (integrableExpSet id F₂))
    (hu₁ : deriv (cgf id F₁) l₁ = u) (hu₂ : deriv (cgf id F₂) l₂ = u)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hbal : α₁ * l₁ + α₂ * l₂ = 0) (hl₂0 : 0 ≤ l₂) :
    u ∈ Icc μ₂ μ₁ ∧
    (⨅ v ∈ Icc μ₂ μ₁, ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) v).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) v).toENNReal) =
      ENNReal.ofReal (α₁ * (l₁ * u - cgf id F₁ l₁) + α₂ * (l₂ * u - cgf id F₂ l₂)) := by
  have hl₁0 : l₁ ≤ 0 := by
    by_contra h
    push_neg at h
    have : 0 < α₁ * l₁ := mul_pos hα₁ h
    nlinarith [mul_nonneg hα₂ hl₂0]
  have hmono₁ := (cgf_deriv_strictMonoOn F₁ hnd₁).monotoneOn
  have hmono₂ := (cgf_deriv_strictMonoOn F₂ hnd₂).monotoneOn
  have hu_le : u ≤ μ₁ := by
    rw [← hu₁, ← mi_mean F₁ μ₁ hm₁ h0₁]; exact hmono₁ hl₁ h0₁ hl₁0
  have hu_ge : μ₂ ≤ u := by
    rw [← hu₂, ← mi_mean F₂ μ₂ hm₂ h0₂]; exact hmono₂ h0₂ hl₂ hl₂0
  have huS : u ∈ Icc μ₂ μ₁ := ⟨hu_ge, hu_le⟩
  exact ⟨huS, (pairwise_rate_min_at_balanced_tilt F₁ F₂ l₁ l₂ u hl₁ hl₂ hu₁ hu₂ α₁ α₂
    hα₁.le hα₂ hbal).2 _ huS⟩


