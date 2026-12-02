-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.unitBallShellFormula_eq_zero_on_sphereTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:24.989793+00:00
-- url     : https://prove2.me/submissions/a79613f2-6857-43fa-ad9d-4db73cd644da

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
    {ψ : E → ℝ} {x : E} (hx : x ∈ Metric.sphere (0 : E) 2) :
    unitBallShellFormula (d := d) ψ x = 0 := by
  unfold unitBallShellFormula
  rw [Metric.mem_sphere, dist_zero_right] at hx
  simp [hx]
end DeGiorgi.SmoothApproximationInternal
