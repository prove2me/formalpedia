-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_of_mem_innerCore
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:16:31.953404+00:00
-- url     : https://prove2.me/submissions/e14fe06b-ff5b-4591-bed0-f317cd11e19e

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_83.hex_58.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_eq_zero_of_mem_ball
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
    (hx : x ∈ Metric.ball (0 : E) (1 - ε)) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  rw [unitBallExtension_eq_of_mem_ball (d := d)]
  · unfold smoothUnitBallExtensionApprox
    rw [sphereOneBlend_eq_zero_of_mem_ball (d := d) hε hx]
    ring
  ·
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    linarith
end DeGiorgi.SmoothApproximationInternal
