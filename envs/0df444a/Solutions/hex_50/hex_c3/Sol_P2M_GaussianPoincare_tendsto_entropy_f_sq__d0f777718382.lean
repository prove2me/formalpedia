-- Prove2me | solution 1 for P2M_GaussianPoincare_tendsto_entropy_f_sq__d0f777718382
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:47.658297+00:00
-- url     : https://prove2.me/submissions/34e5d06d-c727-42d1-8293-3fab4c458853

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_f7.hex_dd.Thm_GaussianPoincare_tendsto_entropy_f_sq

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => Ent[(f · ^2) ; (rademacherLaw (n + 1)).toMeasure])
      atTop (𝓝 (Ent[(f · ^2) ; stdGaussianMeasure])) :=
  tendsto_entropy_f_sq hf
end GaussianPoincare
