-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_of_mem_shellCore
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:16:34.570388+00:00
-- url     : https://prove2.me/submissions/53301dce-2a4d-428c-95c2-d46a497ab1b4

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_22.hex_1a.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_eq_one_of_norm_ge
import Theorems.hex_a0.hex_b6.Thm_DeGiorgi_SmoothApproximationInternal_sphereTwoBlend_eq_one_of_mem_ball
import Theorems.hex_53.hex_8d.Thm_DeGiorgi_unitBallCutoff_eq_two_sub_norm_of_mem_outerShell
import Theorems.hex_63.hex_dd.Thm_DeGiorgi_unitBallRetraction_eq_inversion_of_mem_outerShell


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
    (hxl : 1 + ε < ‖x‖) (hxr : ‖x‖ < 2 - ε) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  have hx_outer : x ∈ unitBallOuterShell (d := d) := by
    constructor <;> linarith
  unfold smoothUnitBallExtensionApprox
  rw [sphereOneBlend_eq_one_of_norm_ge (d := d) hε (le_of_lt hxl)]
  rw [sphereTwoBlend_eq_one_of_mem_ball (d := d) hε]
  · rw [unitBallExtension, unitBallCutoff_eq_two_sub_norm_of_mem_outerShell (d := d) hx_outer,
      unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx_outer]
    simp [unitBallShellFormula]
  · rw [Metric.mem_ball, dist_zero_right]
    linarith
end DeGiorgi.SmoothApproximationInternal
