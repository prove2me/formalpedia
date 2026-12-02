-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.isCompact_sphereOneControl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:49.379064+00:00
-- url     : https://prove2.me/submissions/350ccb33-d0bd-42ee-8e31-c19d884a154a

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
theorem _root_.solution : IsCompact (sphereOneControl (d := d)) := by
  have hclosed : IsClosed (sphereOneControl (d := d)) := by
    unfold sphereOneControl
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  refine (isCompact_closedBall (0 : E) (5 / 4 : ℝ)).of_isClosed_subset hclosed ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2
end DeGiorgi.SmoothApproximationInternal
