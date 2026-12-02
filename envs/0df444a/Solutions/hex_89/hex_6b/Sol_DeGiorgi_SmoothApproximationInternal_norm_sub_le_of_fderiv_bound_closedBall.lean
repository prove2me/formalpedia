-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.norm_sub_le_of_fderiv_bound_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:17:28.456066+00:00
-- url     : https://prove2.me/submissions/08fff6d0-47b2-4182-aaec-e22921da0dcd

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
theorem _root_.solution
    {f : E → ℝ} {C : ℝ} {y : E} {ε : ℝ} {x : E}
    (hf : ∀ z ∈ Metric.closedBall y ε, DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ Metric.closedBall y ε, ‖fderiv ℝ f z‖ ≤ C)
    (hx : x ∈ Metric.closedBall y ε)
    (hε : 0 ≤ ε) :
    ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have hymem : y ∈ Metric.closedBall y ε := Metric.mem_closedBall_self hε
  have h := (convex_closedBall y ε).norm_image_sub_le_of_norm_fderiv_le hf hbound hymem hx
  simpa [norm_sub_rev] using h
end DeGiorgi.SmoothApproximationInternal
