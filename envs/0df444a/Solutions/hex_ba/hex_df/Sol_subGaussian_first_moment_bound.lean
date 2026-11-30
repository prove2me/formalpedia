-- Prove2me | solution 1 for subGaussian_first_moment_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:46.275162+00:00
-- url     : https://prove2.me/submissions/e5955f63-a72b-4fba-a7ee-5ed42c15c956

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_3c.hex_f8.Thm_subGaussian_tail_bound
import Theorems.hex_59.hex_20.Thm_gaussian_tail_integral
import Theorems.hex_6a.hex_29.Thm_integral_abs_subGaussian_zero
import Theorems.hex_9e.hex_fe.Thm_lintegral_eq_lintegral_tail


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    (s t : A)
    (h_int : Integrable (fun ω => X s ω - X t ω) μ)
    (h_int_exp : ∀ l : ℝ, Integrable (fun ω => exp (l * (X s ω - X t ω))) μ) :
    ∫ ω, |X s ω - X t ω| ∂μ ≤ Real.sqrt (2 * Real.pi) * σ * dist s t := by
  set Y : Ω → ℝ := fun ω => X s ω - X t ω
  by_cases hd : dist s t = 0
  · simp only [hd, mul_zero]
    have hY_mgf_le_one : ∀ l : ℝ, μ[fun ω => exp (l * Y ω)] ≤ 1 := fun l => by
      calc μ[fun ω => exp (l * Y ω)]
        _ ≤ exp (l^2 * σ^2 * (dist s t)^2 / 2) := hX s t l
        _ = 1 := by simp [hd]
    have h_eq := integral_abs_subGaussian_zero hY_mgf_le_one h_int_exp
    linarith
  · have hd_pos : 0 < dist s t := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    set τ := σ * dist s t
    have hτ_pos : 0 < τ := mul_pos hσ hd_pos
    calc ∫ ω, |Y ω| ∂μ
      _ ≤ τ * sqrt (2 * π) := by
          have h_int_abs : Integrable (fun ω => |Y ω|) μ := h_int.abs
          have h_tail : ∀ r : ℝ, 0 < r →
              (μ {ω | |Y ω| ≥ r}).toReal ≤ 2 * exp (-r^2 / (2 * τ^2)) := fun r hr => by
            have h_int' : ∀ l : ℝ, Integrable (fun ω => exp (l * (X t ω - X s ω))) μ := fun l => by
              convert h_int_exp (-l) using 2
              simp only [show ∀ ω, l * (X t ω - X s ω) = -l * (X s ω - X t ω) by intro ω; ring]
            have h := subGaussian_tail_bound hσ hX s t r hr hd_pos h_int_exp h_int'
            convert h using 3
            field_simp; ring
          have h_abs_nonneg : 0 ≤ᵐ[μ] (fun ω => |Y ω|) := ae_of_all μ (fun _ => abs_nonneg _)
          have h_abs_meas : AEStronglyMeasurable (fun ω => |Y ω|) μ := h_int_abs.aestronglyMeasurable
          have h_abs_aemeas : AEMeasurable (fun ω => |Y ω|) μ := h_abs_meas.aemeasurable
          rw [integral_eq_lintegral_of_nonneg_ae h_abs_nonneg h_abs_meas]
          rw [lintegral_eq_lintegral_tail h_abs_aemeas h_abs_nonneg]
          have h_tail_ennreal : ∀ r : ℝ, 0 < r →
              μ {ω | r ≤ |Y ω|} ≤ ENNReal.ofReal (2 * exp (-r^2 / (2 * τ^2))) := fun r hr => by
            have h := h_tail r hr
            rw [← ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top]
            convert h using 2
            rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * exp (-r^2 / (2 * τ^2)))]
          have h_lintegral_bound : ∫⁻ t in Ioi (0 : ℝ), μ {ω | t ≤ |Y ω|} ≤
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * exp (-t^2 / (2 * τ^2))) := by
            apply MeasureTheory.lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact h_tail_ennreal t (Set.mem_Ioi.mp ht)
          have h_gaussian_integrable : Integrable (fun t => 2 * exp (-t^2 / (2 * τ^2))) (volume.restrict (Ioi (0 : ℝ))) := by
            apply Integrable.const_mul
            have h_form : (fun t : ℝ => exp (-t^2 / (2 * τ^2))) = (fun t : ℝ => exp (-(1/(2*τ^2)) * t^2)) := by
              ext t; congr 1; field_simp
            rw [h_form]
            exact integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity : 0 < 1 / (2 * τ^2))
          have h_gaussian_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => 2 * exp (-t^2 / (2 * τ^2))) :=
            ae_of_all _ (fun _ => by positivity)
          have h_ofReal_lintegral : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * exp (-t^2 / (2 * τ^2))) =
              ENNReal.ofReal (∫ t in Ioi (0 : ℝ), 2 * exp (-t^2 / (2 * τ^2))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal h_gaussian_integrable h_gaussian_nonneg]
          rw [h_ofReal_lintegral] at h_lintegral_bound
          rw [gaussian_tail_integral hτ_pos] at h_lintegral_bound
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) h_lintegral_bound
      _ = sqrt (2 * π) * σ * dist s t := by ring
