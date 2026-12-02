-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereOneControl_subset_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:20.194512+00:00
-- url     : https://prove2.me/submissions/e2a8a3f5-35c1-48fa-a4fa-4ce0eb136c9c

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
theorem _root_.solution :
    sphereOneControl (d := d) ⊆ Metric.closedBall (0 : E) (5 / 4 : ℝ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2
end DeGiorgi.SmoothApproximationInternal
