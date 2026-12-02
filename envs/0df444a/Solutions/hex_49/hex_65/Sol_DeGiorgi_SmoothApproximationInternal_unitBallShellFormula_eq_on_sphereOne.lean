-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.unitBallShellFormula_eq_on_sphereOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:03.94005+00:00
-- url     : https://prove2.me/submissions/6eb5002c-49b0-41bc-9223-0682c316f78d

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
    {ψ : E → ℝ} {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    unitBallShellFormula (d := d) ψ x = ψ x := by
  unfold unitBallShellFormula
  rw [EuclideanGeometry.inversion_of_mem_sphere hx]
  rw [Metric.mem_sphere, dist_zero_right] at hx
  simp [hx]
  ring
end DeGiorgi.SmoothApproximationInternal
