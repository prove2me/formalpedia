-- Prove2me | solution 1 for LogSobolev.expMeasure_isProbabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:22.407355+00:00
-- url     : https://prove2.me/submissions/835c2f75-2446-4530-93f6-3d47d8dc90b4

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (U : Ω → ℝ)
    (hU_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hU_exp_integrable : Integrable (fun ω => exp (U ω)) μ) :
    IsProbabilityMeasure (expMeasure μ U) := by
  constructor
  simp only [expMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h : ∫⁻ ω, ENNReal.ofReal (exp (U ω)) ∂μ = ENNReal.ofReal (∫ ω, exp (U ω) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact hU_exp_integrable
    · exact Eventually.of_forall (fun ω => le_of_lt (exp_pos (U ω)))
  rw [h, hU_int, ENNReal.ofReal_one]
end LogSobolev
