-- Prove2me | solution 1 for GaussianPoincare.tendsto_integral_deriv_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:43.931019+00:00
-- url     : https://prove2.me/submissions/0c33ca34-e693-43a6-87ac-c8342620f36a

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_7f.hex_38.Thm_GaussianPoincare_rademacherLaw_tendsto_stdGaussian
import Theorems.hex_f5.hex_26.Thm_GaussianPoincare_tendsto_integral_of_tendsto_probabilityMeasure
import Theorems.hex_aa.hex_0d.Thm_GaussianPoincare_derivSqToBCF_apply

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => ∫ x, (deriv f x)^2 ∂(rademacherLaw (n + 1)).toMeasure) atTop
      (𝓝 (∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := by
  have h := tendsto_integral_of_tendsto_probabilityMeasure rademacherLaw_tendsto_stdGaussian
    (derivSqToBCF hf)
  simp only [derivSqToBCF_apply] at h
  exact h
end GaussianPoincare
