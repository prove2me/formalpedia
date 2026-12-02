-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.closedBall_sphereOneRadial_subset_control
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:35.291394+00:00
-- url     : https://prove2.me/submissions/cb3af5b8-7df8-4167-b939-297e2e6b8483

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_f4.hex_86.Thm_DeGiorgi_SmoothApproximationInternal_mem_sphereOneRadial_of_mem_badAnnulusOne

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
theorem _root_.solution {ε : ℝ} {x : E}
    (hε : ε ≤ (1 / 5 : ℝ)) (hx : x ∈ unitBallBadAnnulusOne (d := d) ε) :
    Metric.closedBall (sphereOneRadial x) ε ⊆ sphereOneControl (d := d) := by
  intro z hz
  have hy : sphereOneRadial x ∈ Metric.sphere (0 : E) 1 :=
    mem_sphereOneRadial_of_mem_badAnnulusOne (d := d) (by linarith) hx
  rw [Metric.mem_sphere, dist_zero_right] at hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  constructor
  · have hlow : ‖z‖ ≥ 1 - ε := by
      have hdist : |‖z‖ - 1| ≤ ε := by
        simpa [hy] using le_trans (abs_norm_sub_norm_le z (sphereOneRadial x)) hz
      rw [abs_sub_le_iff] at hdist
      linarith [hdist.1]
    linarith
  · have hupp : ‖z‖ ≤ 1 + ε := by
      have hdist : |‖z‖ - 1| ≤ ε := by
        simpa [hy] using le_trans (abs_norm_sub_norm_le z (sphereOneRadial x)) hz
      rw [abs_sub_le_iff] at hdist
      linarith [hdist.2]
    linarith
end DeGiorgi.SmoothApproximationInternal
