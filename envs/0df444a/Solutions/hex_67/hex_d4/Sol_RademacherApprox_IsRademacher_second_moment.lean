-- Prove2me | solution 1 for RademacherApprox.IsRademacher.second_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:12:55.998391+00:00
-- url     : https://prove2.me/submissions/bf49d90c-3dc1-4fff-a022-6aa75d723a9b

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Theorems.hex_9e.hex_b9.Thm_RademacherApprox_rademacher_second_moment

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RademacherApprox
namespace IsRademacher
theorem _root_.solution {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → ℝ} (hε : Measurable ε) (h : IsRademacher P ε) : ∫ x, (ε x) ^ 2 ∂P = 1 := by
  have : ∫ x, x ^ 2 ∂(P.map ε) = ∫ x, (ε x) ^ 2 ∂P :=
    integral_map hε.aemeasurable (aestronglyMeasurable_id.pow _)
  rw [← this, h]
  exact rademacher_second_moment
end IsRademacher
end RademacherApprox
