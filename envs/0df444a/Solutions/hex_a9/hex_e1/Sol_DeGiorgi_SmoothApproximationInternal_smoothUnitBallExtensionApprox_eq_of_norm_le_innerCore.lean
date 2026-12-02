-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_of_norm_le_innerCore
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:16:33.97715+00:00
-- url     : https://prove2.me/submissions/53ed6bc9-724d-48b9-b6b0-3dc3c78f1a6e

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_a4.hex_f3.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_eq_zero_of_norm_le
import Theorems.hex_21.hex_91.Thm_DeGiorgi_unitBallExtension_eq_of_mem_ball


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
theorem _root_.solution {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hx : ‖x‖ ≤ 1 - ε) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  have hxball : x ∈ Metric.ball (0 : E) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  unfold smoothUnitBallExtensionApprox
  rw [sphereOneBlend_eq_zero_of_norm_le (d := d) hε hx]
  rw [unitBallExtension_eq_of_mem_ball (d := d) hxball]
  ring
end DeGiorgi.SmoothApproximationInternal
