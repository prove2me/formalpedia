-- Prove2me | solution 1 for LogSobolev.optimalU_mul_Y_eq_toReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:01.790466+00:00
-- url     : https://prove2.me/submissions/618872cd-526e-4b4e-b1ff-53e2ae82ec15

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_34.hex_36.Thm_LogSobolev_optimalU_mul_Y

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
omit [MeasurableSpace Ω]
namespace LogSobolev
theorem _root_.solution (Y : Ω → ℝ) (mean : ℝ) (hY_nn : 0 ≤ Y) (ω : Ω) :
    ((optimalU Y mean ω) * (Y ω : EReal)).toReal = optimalU_mul_Y_toReal Y mean ω := by
  unfold optimalU_mul_Y_toReal
  rw [optimalU_mul_Y Y mean hY_nn ω]
  split_ifs with hY
  · rfl
  · rfl
end LogSobolev
