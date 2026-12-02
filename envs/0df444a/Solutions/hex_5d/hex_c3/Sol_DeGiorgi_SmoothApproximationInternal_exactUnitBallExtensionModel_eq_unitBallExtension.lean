-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.exactUnitBallExtensionModel_eq_unitBallExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:31.434382+00:00
-- url     : https://prove2.me/submissions/ef02f0dc-0b0a-479f-9376-1b3d4d5efea9

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_1e.hex_cb.Thm_DeGiorgi_SmoothApproximationInternal_exactUnitBallShellOrZero_eq_unitBallExtension
import Theorems.hex_8f.hex_e4.Thm_DeGiorgi_unitBallRetraction_eq_self_of_norm_le_one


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
    {ψ : E → ℝ} :
    exactUnitBallExtensionModel (d := d) ψ = unitBallExtension (d := d) ψ := by
  classical
  funext x
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1
  · have hnorm : ‖x‖ ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact hx
    have hret : unitBallRetraction (d := d) x = x :=
      unitBallRetraction_eq_self_of_norm_le_one (d := d) hnorm
    have hcut : unitBallCutoff (d := d) x = 1 := by
      unfold unitBallCutoff
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    unfold exactUnitBallExtensionModel
    simp [hx, unitBallExtension, hret, hcut]
  · unfold exactUnitBallExtensionModel
    simp [hx, exactUnitBallShellOrZero_eq_unitBallExtension (d := d) hx]
end DeGiorgi.SmoothApproximationInternal
