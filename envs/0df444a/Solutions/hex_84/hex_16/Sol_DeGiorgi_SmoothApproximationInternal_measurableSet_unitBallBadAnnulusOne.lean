-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.measurableSet_unitBallBadAnnulusOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:15:57.861222+00:00
-- url     : https://prove2.me/submissions/ce5ea99c-9d5a-4718-accb-948db91354ad

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution (ε : ℝ) :
    MeasurableSet (unitBallBadAnnulusOne (d := d) ε) := by
  unfold unitBallBadAnnulusOne
  exact measurableSet_lt measurable_const measurable_norm
    |>.inter (measurableSet_lt measurable_norm measurable_const)
end DeGiorgi.SmoothApproximationInternal
