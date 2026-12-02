-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionGradCandidate_eq_grad_of_not_mem_spheres
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:01.348503+00:00
-- url     : https://prove2.me/submissions/a3e2fdd6-0d44-4957-b577-35039dfd0bde

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_f9.hex_41.Thm_DeGiorgi_SmoothApproximationInternal_fderiv_unitBallExtension_eq_zero_of_norm_gt_two
import Theorems.hex_0b.hex_0a.Thm_DeGiorgi_SmoothApproximationInternal_fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell
import Theorems.hex_d8.hex_ed.Thm_DeGiorgi_fderiv_unitBallExtension_eq_of_mem_ball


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
    {ψ : E → ℝ} {x : E}
    (hx1 : x ∉ Metric.sphere (0 : E) 1)
    (hx2 : x ∉ Metric.sphere (0 : E) 2) :
    smoothUnitBallExtensionGradCandidate (d := d) ψ x =
      smoothUnitBallExtensionGrad (d := d) ψ x := by
  classical
  unfold smoothUnitBallExtensionGradCandidate smoothUnitBallExtensionGrad
  ext i
  by_cases hlt1 : ‖x‖ < 1
  · have hxball : x ∈ Metric.ball (0 : E) 1 := by
      rwa [Metric.mem_ball, dist_zero_right]
    simpa [smoothUnitBallExtensionFDerivCandidate, hlt1, PiLp.toLp_apply] using
      (congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
        (fderiv_unitBallExtension_eq_of_mem_ball (d := d) hxball)).symm
  · have hge1 : 1 ≤ ‖x‖ := by linarith
    by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := by
        rw [Metric.mem_sphere, dist_zero_right] at hx1
        have hx1' : (1 : ℝ) ≠ ‖x‖ := by simpa [eq_comm] using hx1
        exact lt_of_le_of_ne hge1 hx1'
      have hxShell : x ∈ unitBallOuterShell (d := d) := by
        constructor <;> linarith
      simpa [smoothUnitBallExtensionFDerivCandidate, hlt1, hxShell, PiLp.toLp_apply] using
        (congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
          (fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hxShell)).symm
    · have hge2 : 2 ≤ ‖x‖ := by linarith
      have hgt2 : 2 < ‖x‖ := by
        rw [Metric.mem_sphere, dist_zero_right] at hx2
        have hx2' : (2 : ℝ) ≠ ‖x‖ := by simpa [eq_comm] using hx2
        exact lt_of_le_of_ne hge2 hx2'
      have hnotOuter : x ∉ unitBallOuterShell (d := d) := by
        intro hxOuter
        linarith [hxOuter.2, hge2]
      simpa [smoothUnitBallExtensionFDerivCandidate, hlt1, hnotOuter, PiLp.toLp_apply] using
        (congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
          (fderiv_unitBallExtension_eq_zero_of_norm_gt_two (d := d) hgt2)).symm
end DeGiorgi.SmoothApproximationInternal
