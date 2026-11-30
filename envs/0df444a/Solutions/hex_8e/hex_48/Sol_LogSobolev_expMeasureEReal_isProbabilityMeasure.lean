-- Prove2me | solution 1 for LogSobolev.expMeasureEReal_isProbabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:39.508129+00:00
-- url     : https://prove2.me/submissions/9c0fe35a-0b38-4ce1-aae5-e5d785bcb640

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
    (U : Ω → EReal) (_hU_meas : Measurable U)
    (hU_int : expIntegralEReal μ U = 1) :
    IsProbabilityMeasure (expMeasureEReal μ U) := by
  constructor
  simp only [expMeasureEReal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hU_int
end LogSobolev
