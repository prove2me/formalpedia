-- Prove2me | solution 1 for LogSobolev.logExtendedReal_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:01:51.988182+00:00
-- url     : https://prove2.me/submissions/3aa1d385-81ef-48b6-b324-a1a564cb9799

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution : logExtendedReal 0 = ⊥ := by
  simp only [logExtendedReal, ENNReal.ofReal_zero, ENNReal.log_zero]
end LogSobolev
