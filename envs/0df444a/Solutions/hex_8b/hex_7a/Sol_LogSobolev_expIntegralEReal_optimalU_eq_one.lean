-- Prove2me | solution 1 for LogSobolev.expIntegralEReal_optimalU_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:02.830884+00:00
-- url     : https://prove2.me/submissions/1c3e90c1-c770-497d-9e81-52752077192f

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_b7.hex_8c.Thm_LogSobolev_exp_optimalU

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ) :
    expIntegralEReal μ (optimalU Y (∫ ω, Y ω ∂μ)) = 1 := by
  unfold expIntegralEReal
  -- Compute the lintegral
  have h_exp : ∀ᵐ ω ∂μ, (optimalU Y (∫ ω', Y ω' ∂μ) ω).exp =
      ENNReal.ofReal (Y ω / ∫ ω', Y ω' ∂μ) := by
    filter_upwards [hY_nn] with ω hY_nn_ω
    rw [exp_optimalU Y _ hY_mean_pos]
    split_ifs with hY_pos
    · rfl
    · -- Y ω ≤ 0 but Y ω ≥ 0, so Y ω = 0
      have hY_zero : Y ω = 0 := le_antisymm (le_of_not_gt hY_pos) hY_nn_ω
      simp [hY_zero]
  rw [lintegral_congr_ae h_exp]
  -- Now compute ∫⁻ ENNReal.ofReal (Y ω / E[Y])
  rw [← ENNReal.ofReal_one]
  -- ∫ Y / E[Y] = 1
  have h_div : ∫ ω, Y ω / ∫ ω', Y ω' ∂μ ∂μ = 1 := by
    have h_smul : ∫ ω, Y ω / (∫ ω', Y ω' ∂μ) ∂μ = (∫ ω, Y ω ∂μ) * (∫ ω', Y ω' ∂μ)⁻¹ := by
      simp_rw [div_eq_mul_inv]
      exact integral_mul_const_of_integrable hY_int
    rw [h_smul, mul_inv_cancel₀ (ne_of_gt hY_mean_pos)]
  rw [← h_div]
  -- Convert lintegral of ofReal to integral
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · exact hY_int.div_const _
  · filter_upwards [hY_nn] with ω hω
    exact div_nonneg hω (le_of_lt hY_mean_pos)
end LogSobolev
