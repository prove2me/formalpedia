-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.integral_norm_bump_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:34.610934+00:00
-- url     : https://prove2.me/submissions/3044381e-b46f-42c2-b4a1-028ce3ce1bb6

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_df.hex_0a.Thm_GroundTheory_Automorphic_Sobolev_bump_eq_zero
import Theorems.hex_37.hex_11.Thm_GroundTheory_Automorphic_Sobolev_norm_bump_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∫ x, ‖bump x₀ hr x‖ ≤ volume.real (Metric.closedBall x₀ (2 * r)) := by
  rw [← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
  refine integral_mono (bump x₀ hr).integrable.norm ?_ fun x ↦ ?_
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  · by_cases hx : x ∈ Metric.closedBall x₀ (2 * r)
    · rw [Set.indicator_of_mem hx]; exact norm_bump_le x₀ hr x
    · rw [Set.indicator_of_notMem hx, bump_eq_zero x₀ hr hx, norm_zero]
end GroundTheory.Automorphic.Sobolev
