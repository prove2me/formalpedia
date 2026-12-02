-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.measure_unitBallBadAnnulusOne_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:19:43.328846+00:00
-- url     : https://prove2.me/submissions/7248fda8-ee00-4e3f-be16-0240859a8175

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_a4.hex_81.Thm_DeGiorgi_SmoothApproximationInternal_badAnnulusOne_subset_sphereOneControl
import Theorems.hex_6e.hex_57.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneControl_subset_closedBall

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
theorem _root_.solution (n : ℕ) :
    volume (unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) < ⊤ := by
  refine lt_of_le_of_lt
    (measure_mono (badAnnulusOne_subset_sphereOneControl (d := d) n |>.trans
      sphereOneControl_subset_closedBall)) ?_
  simpa using
    (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := (5 / 4 : ℝ)))
end DeGiorgi.SmoothApproximationInternal
