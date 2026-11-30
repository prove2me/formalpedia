-- Prove2me | solution 1 for RademacherApprox.IsRademacher.expectation_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:59:15.428784+00:00
-- url     : https://prove2.me/submissions/cfdcf0e5-8d57-45a2-979b-4926c55fd84a

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Theorems.hex_8a.hex_85.Thm_RademacherApprox_rademacher_expectation_zero

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RademacherApprox
namespace IsRademacher
theorem _root_.solution {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → ℝ} (hε : Measurable ε) (h : IsRademacher P ε) : ∫ x, ε x ∂P = 0 := by
  have : ∫ x, x ∂(P.map ε) = ∫ x, ε x ∂P := integral_map hε.aemeasurable aestronglyMeasurable_id
  rw [← this, h]
  exact rademacher_expectation_zero
end IsRademacher
end RademacherApprox
