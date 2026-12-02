-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.measure_unitBallBadAnnulusTwo_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:19:47.190564+00:00
-- url     : https://prove2.me/submissions/620183b6-de58-4151-b24f-e23f40e49ba4

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_fa.hex_93.Thm_DeGiorgi_SmoothApproximationInternal_badAnnulusTwo_subset_sphereTwoControl
import Theorems.hex_eb.hex_4b.Thm_DeGiorgi_SmoothApproximationInternal_sphereTwoControl_subset_closedBall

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
    volume (unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) < ⊤ := by
  refine lt_of_le_of_lt
    (measure_mono (badAnnulusTwo_subset_sphereTwoControl (d := d) n |>.trans
      sphereTwoControl_subset_closedBall)) ?_
  simpa using
    (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := (9 / 4 : ℝ)))
end DeGiorgi.SmoothApproximationInternal
