-- Prove2me | solution 1 for LogSobolev.exp_optimalU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:20.894279+00:00
-- url     : https://prove2.me/submissions/e79e85ee-53da-4426-98c5-3aa454c838e0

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
omit [MeasurableSpace Ω]
namespace LogSobolev
theorem _root_.solution (Y : Ω → ℝ) (mean : ℝ) (hmean : 0 < mean) (ω : Ω) :
    (optimalU Y mean ω).exp = if 0 < Y ω then ENNReal.ofReal (Y ω / mean) else 0 := by
  unfold optimalU
  split_ifs with hY
  · -- Y ω > 0
    rw [EReal.exp_coe, exp_sub, exp_log hY, exp_log hmean, div_eq_mul_inv]
  · -- Y ω ≤ 0
    exact EReal.exp_bot
end LogSobolev
