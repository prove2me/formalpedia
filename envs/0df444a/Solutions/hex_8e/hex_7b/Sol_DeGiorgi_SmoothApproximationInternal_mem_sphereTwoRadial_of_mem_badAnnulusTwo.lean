-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.mem_sphereTwoRadial_of_mem_badAnnulusTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:17:11.148507+00:00
-- url     : https://prove2.me/submissions/ec267fcf-2088-4698-949c-f44574183a3d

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
theorem _root_.solution {ε : ℝ} (hε : ε < 2) {x : E}
    (hx : x ∈ unitBallBadAnnulusTwo (d := d) ε) :
    sphereTwoRadial x ∈ Metric.sphere (0 : E) 2 := by
  have hxnorm : 0 < ‖x‖ := by linarith [hx.1, hε]
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  rw [Metric.mem_sphere, dist_zero_right, sphereTwoRadial, norm_smul, Real.norm_eq_abs]
  have hmul : |2 / ‖x‖| * ‖x‖ = 2 := by
    rw [abs_of_nonneg (by positivity)]
    field_simp [hx0]
  simpa using hmul
end DeGiorgi.SmoothApproximationInternal
