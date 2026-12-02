-- Prove2me | solution 1 for DeGiorgi.disjoint_ball_zero_one_outerShell_union_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:07:08.174318+00:00
-- url     : https://prove2.me/submissions/0bbb4037-840d-4e5c-b132-0b76ddb1a83a

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution :
    Disjoint (Metric.ball (0 : E) 1 ∪ unitBallOuterShell (d := d)) (Metric.sphere (0 : E) 1) := by
  refine disjoint_left.2 ?_
  intro x hx hs
  rw [Metric.mem_sphere, dist_zero_right] at hs
  rcases hx with hx | hx
  · rw [Metric.mem_ball, dist_zero_right] at hx
    linarith
  · linarith [hx.1]
end DeGiorgi
