-- Prove2me | solution 1 for subGaussian_finite_max_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:52.799387+00:00
-- url     : https://prove2.me/submissions/8bf9fe4a-6c73-4f2e-a180-bf4a737e8988

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_f5.hex_38.Thm_P2M_biSup_eq_sup__of_finset_a11ea021ce68
import Theorems.hex_3c.hex_f8.Thm_expected_max_subGaussian


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    (T : Finset A) (hT : T.Nonempty) (hT_card : 2 ≤ T.card)
    (t₀ : A) (ht₀ : t₀ ∈ T) (hcenter : ∀ ω, X t₀ ω = 0)
    (hX_meas : ∀ t, Measurable (X t))
    -- Additional hypotheses for the MGF method
    (hX_int : ∀ t ∈ T, Integrable (X t) μ)
    (hX_int_exp : ∀ t ∈ T, ∀ l : ℝ, Integrable (fun ω => exp (l * X t ω)) μ)
    -- Non-degeneracy: diam > 0 (otherwise the bound is trivial but requires extra work)
    (hdiam_pos : 0 < Metric.diam (T : Set A)) :
    μ[fun ω => ⨆ t ∈ T, X t ω] ≤ σ * Metric.diam (T : Set A) * sqrt (2 * log T.card) := by
  have h_biSup_eq : ∀ ω, ⨆ t ∈ T, X t ω = T.sup' hT (fun t => X t ω) := fun ω =>
    biSup_eq_sup'_of_finset hT (fun t => X t ω) ⟨t₀, ht₀, le_of_eq (hcenter ω).symm⟩
  set σ' := σ * Metric.diam (T : Set A) with hσ'_def
  have hσ' : 0 < σ' := mul_pos hσ hdiam_pos
  have h_cgf_bound : ∀ t ∈ T, ∀ l, cgf (X t) μ l ≤ l^2 * σ'^2 / 2 := by
    intro t ht l
    unfold cgf mgf
    have h_mgf_bound : μ[fun ω => exp (l * X t ω)] ≤ exp (l^2 * σ'^2 / 2) := by
      have h1 : μ[fun ω => exp (l * X t ω)] = μ[fun ω => exp (l * (X t ω - X t₀ ω))] := by
        congr 1; ext ω; simp only [hcenter ω, sub_zero]
      rw [h1]
      calc μ[fun ω => exp (l * (X t ω - X t₀ ω))]
        _ ≤ exp (l^2 * σ^2 * (dist t t₀)^2 / 2) := hX t t₀ l
        _ ≤ exp (l^2 * σ'^2 / 2) := by
            apply exp_le_exp.mpr
            apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
            have hdist : (dist t t₀)^2 ≤ (Metric.diam (T : Set A))^2 := by
              apply sq_le_sq'
              · calc -(Metric.diam (T : Set A))
                  _ ≤ 0 := neg_nonpos.mpr Metric.diam_nonneg
                  _ ≤ dist t t₀ := dist_nonneg
              · exact Metric.dist_le_diam_of_mem (Finset.finite_toSet T).isBounded ht ht₀
            calc l^2 * σ^2 * (dist t t₀)^2
              _ ≤ l^2 * σ^2 * (Metric.diam (T : Set A))^2 := by
                  apply mul_le_mul_of_nonneg_left hdist (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              _ = l^2 * σ'^2 := by rw [hσ'_def, mul_pow]; ring
    have h_mgf_pos : 0 < μ[fun ω => exp (l * X t ω)] := integral_exp_pos (hX_int_exp t ht l)
    calc log (μ[fun ω => exp (l * X t ω)])
      _ ≤ log (exp (l^2 * σ'^2 / 2)) := log_le_log h_mgf_pos h_mgf_bound
      _ = l^2 * σ'^2 / 2 := log_exp _
  have h_result := expected_max_subGaussian (ι := A) (s := T) hσ' hT hT_card
    (fun t ht => hX_meas t)
    (fun t ht => hX_int t ht)
    (fun t ht l => h_cgf_bound t ht l)
    (fun t ht l => hX_int_exp t ht l)
  calc ∫ ω, ⨆ t ∈ T, X t ω ∂μ
    _ = ∫ ω, T.sup' hT (fun t => X t ω) ∂μ := by congr 1; ext ω; exact h_biSup_eq ω
    _ ≤ σ' * sqrt (2 * log T.card) := h_result
