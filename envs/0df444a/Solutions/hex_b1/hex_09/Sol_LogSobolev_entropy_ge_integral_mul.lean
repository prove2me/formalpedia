-- Prove2me | solution 1 for LogSobolev.entropy_ge_integral_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:02.62517+00:00
-- url     : https://prove2.me/submissions/c1437192-a180-4570-b4dd-f9d0f39ec13a

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_6e.hex_45.Thm_LogSobolev_expMeasure_isProbabilityMeasure
import Theorems.hex_12.hex_12.Thm_LogSobolev_entropy_sub_eq_entropy_expMeasure
import Theorems.hex_07.hex_a1.Thm_LogSobolev_entropy_nonneg


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (U Y : Ω → ℝ) (hU_meas : Measurable U) (hY_meas : Measurable Y)
    (hU_exp_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hU_exp_integrable : Integrable (fun ω => exp (U ω)) μ)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hUY_int : Integrable (fun ω => U ω * Y ω) μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ)
    (hg_int : Integrable (fun ω => Y ω * exp (-U ω)) (expMeasure μ U))
    (hglogg_int : Integrable (fun ω => (Y ω * exp (-U ω)) * log (Y ω * exp (-U ω)))
        (expMeasure μ U)) :
    ∫ ω, U ω * Y ω ∂μ ≤ entropy μ Y := by
  have hν_prob : IsProbabilityMeasure (expMeasure μ U) :=
    expMeasure_isProbabilityMeasure U hU_exp_int hU_exp_integrable
  have h_eq := entropy_sub_eq_entropy_expMeasure U Y hU_meas hY_meas hU_exp_int
    hY_nn hUY_int hY_log_int
  have hg_nn : 0 ≤ᵐ[expMeasure μ U] (fun ω => Y ω * exp (-U ω)) := by
    simp only [expMeasure, EventuallyLE, Pi.zero_apply]
    rw [ae_withDensity_iff hU_meas.exp.ennreal_ofReal]
    filter_upwards [hY_nn] with ω hω _
    exact mul_nonneg hω (le_of_lt (exp_pos _))
  have h_nonneg := entropy_nonneg hg_nn hg_int hglogg_int
  linarith [h_eq, h_nonneg]
end LogSobolev
