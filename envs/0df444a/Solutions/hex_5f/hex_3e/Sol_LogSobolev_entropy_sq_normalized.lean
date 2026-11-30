-- Prove2me | solution 1 for LogSobolev.entropy_sq_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:11:43.7569+00:00
-- url     : https://prove2.me/submissions/dde236af-e84b-4a1c-9866-b928a080385d

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_norm : ∫ ω, (f ω)^2 ∂μ = 1) :
    entropy μ (f · ^2) = ∫ ω, (f ω)^2 * log ((f ω)^2) ∂μ := by
  simp only [entropy, hf_norm, log_one, mul_zero, sub_zero]
end LogSobolev
