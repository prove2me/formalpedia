-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.iInter_unitBallBadAnnulusOne_eq_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:19:47.672263+00:00
-- url     : https://prove2.me/submissions/67528dc5-9f67-44f3-b79d-6520148890cd

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_e9.hex_13.Thm_DeGiorgi_SmoothApproximationInternal_unitBallApproxEps_pos
import Theorems.hex_2b.hex_48.Thm_DeGiorgi_SmoothApproximationInternal_tendsto_unitBallApproxEps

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
theorem _root_.solution :
    (⋂ n : ℕ, unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) =
      Metric.sphere (0 : E) 1 := by
  ext x
  constructor
  · intro hx
    rw [Metric.mem_sphere, dist_zero_right]
    by_cases hEq : ‖x‖ = 1
    · exact hEq
    · have hgap : 0 < |‖x‖ - 1| := abs_pos.mpr (sub_ne_zero.mpr hEq)
      have hev : ∀ᶠ n in atTop, unitBallApproxEps n < |‖x‖ - 1| :=
        tendsto_unitBallApproxEps (Iio_mem_nhds hgap)
      rcases (eventually_atTop.1 hev) with ⟨N, hN⟩
      have hxN := mem_iInter.1 hx N
      have hlt : unitBallApproxEps N < |‖x‖ - 1| := hN N le_rfl
      rcases hxN with ⟨hx1, hx2⟩
      have habs : |‖x‖ - 1| < unitBallApproxEps N := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith
      linarith
  · intro hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    refine mem_iInter.2 ?_
    intro n
    constructor <;> simp [hx, unitBallApproxEps_pos n]
end DeGiorgi.SmoothApproximationInternal
