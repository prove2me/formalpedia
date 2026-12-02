-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.isCompact_sphereTwoControl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:49.820753+00:00
-- url     : https://prove2.me/submissions/2db43e84-0d7b-4803-a6e2-45e129a5cd51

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
theorem _root_.solution : IsCompact (sphereTwoControl (d := d)) := by
  have hclosed : IsClosed (sphereTwoControl (d := d)) := by
    unfold sphereTwoControl
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  refine (isCompact_closedBall (0 : E) (9 / 4 : ℝ)).of_isClosed_subset hclosed ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2
end DeGiorgi.SmoothApproximationInternal
