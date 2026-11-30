-- Prove2me | solution 1 for LogSobolev.optimalU_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:18.053071+00:00
-- url     : https://prove2.me/submissions/11618b61-aa44-4c36-8544-a6f3613e2b26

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
theorem _root_.solution (Y : Ω → ℝ) (hY_meas : Measurable Y) (mean : ℝ) :
    Measurable (optimalU Y mean) := by
  unfold optimalU
  apply Measurable.ite
  · exact measurableSet_lt measurable_const hY_meas
  · exact (hY_meas.log.sub measurable_const).coe_real_ereal
  · exact measurable_const
end LogSobolev
