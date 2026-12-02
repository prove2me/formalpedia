-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.tendsto_smoothUnitBallExtensionApprox_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:27.293875+00:00
-- url     : https://prove2.me/submissions/8c82ddcc-138a-4f48-96e2-6d89eb66dd1f

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_e9.hex_13.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_pos
import Theorems.hex_2b.hex_48.Thm_DeGiorgi_SmoothApproximationInternal_tendsto_unitBallApproxEps
import Theorems.hex_72.hex_fa.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_mem_innerCore
import Theorems.hex_61.hex_70.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_mem_shellCore
import Theorems.hex_cc.hex_4a.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_norm_ge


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
    (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ ≠ 2) :
    Tendsto
      (fun n => smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x)
      atTop (nhds (unitBallExtension (d := d) ψ x)) := by
  have hε := tendsto_unitBallApproxEps
  by_cases hlt1 : ‖x‖ < 1
  · have hgap : 0 < 1 - ‖x‖ := by linarith
    have hev :
        ∀ᶠ n in atTop, unitBallApproxEps n < 1 - ‖x‖ := hε (Iio_mem_nhds hgap)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hxball : x ∈ Metric.ball (0 : E) (1 - unitBallApproxEps n) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact (smoothUnitBallExtensionApprox_eq_of_mem_innerCore (d := d)
      (unitBallApproxEps_pos n) hxball).symm
  · have hge1 : 1 ≤ ‖x‖ := by linarith
    by_cases hlt2 : ‖x‖ < 2
    · have hgt1 : 1 < ‖x‖ := by
        have hx1' : (1 : ℝ) ≠ ‖x‖ := by simpa [eq_comm] using hx1
        exact lt_of_le_of_ne hge1 hx1'
      let δ : ℝ := min (‖x‖ - 1) (2 - ‖x‖)
      have hδ : 0 < δ := by
        dsimp [δ]
        exact lt_min (by linarith) (by linarith)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < δ := hε (Iio_mem_nhds hδ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hxl : 1 + unitBallApproxEps n < ‖x‖ := by
        dsimp [δ] at hn
        have : unitBallApproxEps n < ‖x‖ - 1 := lt_of_lt_of_le hn (min_le_left _ _)
        linarith
      have hxr : ‖x‖ < 2 - unitBallApproxEps n := by
        dsimp [δ] at hn
        have : unitBallApproxEps n < 2 - ‖x‖ := lt_of_lt_of_le hn (min_le_right _ _)
        linarith
      exact (smoothUnitBallExtensionApprox_eq_of_mem_shellCore (d := d)
        (unitBallApproxEps_pos n) hxl hxr).symm
    · have hge2 : 2 ≤ ‖x‖ := by linarith
      have hgt2 : 2 < ‖x‖ := by
        have hx2' : (2 : ℝ) ≠ ‖x‖ := by simpa [eq_comm] using hx2
        exact lt_of_le_of_ne hge2 hx2'
      have hgap : 0 < ‖x‖ - 2 := by linarith
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < ‖x‖ - 2 := hε (Iio_mem_nhds hgap)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hxge : 2 + unitBallApproxEps n ≤ ‖x‖ := by linarith
      exact (smoothUnitBallExtensionApprox_eq_of_norm_ge (d := d)
        (unitBallApproxEps_pos n) hxge).symm
end DeGiorgi.SmoothApproximationInternal
