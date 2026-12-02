-- Prove2me | solution 1 for MLLangevin.General.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:58:14.331668+00:00
-- url     : https://prove2.me/submissions/5d857777-4457-4e56-9a6b-8b9737afc899

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting
import Theorems.hex_31.hex_5b.Thm_MLLangevin_General_variance_estimator_le

open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution :
    ∃ cu : ℝ, ∀ {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → ℝ≥0 → Ω → Rd d), (∀ r, EthierKurtz.IsStandardBrownian P (B r)) →
      iIndepFun (fun r ω => fun t => B r t ω) P →
      ∀ (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)),
      (∃ K, LipschitzWith K b) → (∃ K, LipschitzWith K σ) →
      ∀ (f : Rd d → ℝ), (∃ K, LipschitzWith K f) →
      ∀ (πγ : ℝ → Measure (Rd d)) (α 𝔞 η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₄ : ℝ),
      0 < α → 1 ≤ 𝔞 → 𝔞 ≤ 2 → 0 < η₀ → η₀ ≤ 1 / 2 → α * η₀ ≤ 1 →
      (∀ r, H1 P b σ (B r) f πγ α η₀ c₁) → (∀ r, H2 P b σ (B r) x₀ η₀ 𝔞 c₂) →
      (∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄) →
      ∀ (γ₀ : ℝ) (R : ℕ) (τ T₀ : ℝ), 0 < γ₀ → γ₀ ≤ η₀ → 1 ≤ R → 0 < T₀ → 0 < τ →
      τ ≤ geomHorizon T₀ 𝔞 R / 2 →
      evariance (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) P
        ≤ ENNReal.ofReal (cu * lipConst f ^ 2 / (α * T₀)
            * (c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R)) := by
  refine ⟨10000, ?_⟩
  intro d Ω _ P _ B hB hind b σ hb hσ f hf πγ α 𝔞 η₀ x₀ c₁ c₂ c₄ hα h𝔞1 h𝔞2 hη₀ hη₀2 hαη
    hH1 hH2 hH4 γ₀ R τ T₀ hγ₀ hγη hR hT₀ hτ hτR
  have hαγ : α * γ₀ ≤ 1 := (mul_le_mul_of_nonneg_left hγη hα.le).trans hαη
  obtain ⟨hmem, hv⟩ := variance_estimator_le P B hB hind b σ hb hσ f hf πγ α 𝔞 η₀ x₀ c₁ c₂ c₄ hα
    ⟨h𝔞1, h𝔞2⟩ hη₀2 hH1 hH2 hH4 γ₀ ⟨hγ₀, hγη⟩ hαγ R τ T₀ hτ.le hT₀ (by linarith)
  rw [← hmem.ofReal_variance_eq]
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_div_assoc] using hv)
