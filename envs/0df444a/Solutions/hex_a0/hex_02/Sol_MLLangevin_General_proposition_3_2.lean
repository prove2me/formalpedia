-- Prove2me | solution 1 for MLLangevin.General.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:43:39.446646+00:00
-- url     : https://prove2.me/submissions/96af6ce1-7124-445a-8e53-803de27acc1c

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting
import Theorems.hex_5a.hex_21.Thm_MLLangevin_General_bias_estimator_le

open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℕ → ℝ≥0 → Ω → Rd d)
    (hB : ∀ r, EthierKurtz.IsStandardBrownian P (B r))
    (hind : iIndepFun (fun r ω => fun t => B r t ω) P)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f)
    (π : Measure (Rd d)) [IsProbabilityMeasure π] (πγ : ℝ → Measure (Rd d))
    (α 𝔞 δ η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₃ c₄ : ℝ)
    (hπγ : ∀ γ ∈ Set.Ioc (0 : ℝ) η₀, IsProbabilityMeasure (πγ γ))
    (hfπ : Integrable f π) (hfπγ : ∀ γ ∈ Set.Ioc (0 : ℝ) η₀, Integrable f (πγ γ))
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2) (hη₀ : 0 < η₀ ∧ η₀ ≤ 1)
    (hH1 : ∀ r, H1 P b σ (B r) f πγ α η₀ c₁) (hH3 : H3 f π πγ η₀ 𝔞 δ c₃)
    (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (R : ℕ) (hR : 1 ≤ R) (τ T₀ : ℝ) (hτ : 0 < τ)
    (hT₀ : 0 < T₀) (hτR : 2 * τ ≤ geomHorizon T₀ 𝔞 R) :
    Integrable (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) P ∧
      |∫ ω, estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f ω ∂P - ∫ y, f y ∂π|
        ≤ c₃ * lipConst f * levelStep γ₀ R ^ δ
          + 8 * Real.exp (2 * α * γ₀) * c₁ x₀ * lipConst f / (α * T₀) * Real.exp (-α * τ)
            * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) := by
  have h := bias_estimator_le P B hB b σ hb hσ f hf π πγ α 𝔞 δ η₀ x₀ c₁ c₃ c₄ hα h𝔞.1 hH1 hH3 hH4
    γ₀ hγ₀ R τ T₀ hτ.le hT₀ hτR
  refine ⟨h.1, h.2.trans ?_⟩
  have hK0 : 0 ≤ c₁ x₀ * lipConst f := by
    have h0 := hH1 0 x₀ γ₀ ⟨hγ₀.1, hγ₀.2⟩ 0
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hQ : 0 ≤ c₁ x₀ * lipConst f / (α * T₀) * Real.exp (-α * τ)
      * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) := by
    have := Real.exp_pos (-α * τ)
    have : 0 < (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have : 0 < α * T₀ := mul_pos hα hT₀
    positivity
  have hE : Real.exp (α * γ₀) ≤ Real.exp (2 * α * γ₀) :=
    Real.exp_le_exp.mpr (by nlinarith [hγ₀.1])
  have e1 : 8 * Real.exp (α * γ₀) * c₁ x₀ * lipConst f / (α * T₀) * Real.exp (-α * τ)
      * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) = 8 * Real.exp (α * γ₀) * (c₁ x₀ * lipConst f / (α * T₀)
        * Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ))) := by ring
  have e2 : 8 * Real.exp (2 * α * γ₀) * c₁ x₀ * lipConst f / (α * T₀) * Real.exp (-α * τ)
      * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) = 8 * Real.exp (2 * α * γ₀) * (c₁ x₀ * lipConst f
        / (α * T₀) * Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ))) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_right hE hQ
  linarith
