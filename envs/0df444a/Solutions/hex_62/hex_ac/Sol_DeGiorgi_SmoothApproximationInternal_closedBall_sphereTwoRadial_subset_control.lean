-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.closedBall_sphereTwoRadial_subset_control
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:49.46669+00:00
-- url     : https://prove2.me/submissions/bcf9fd59-dc05-400c-a51d-1c11e3c425ef

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_8e.hex_7b.Thm_DeGiorgi_SmoothApproximationInternal_mem_sphereTwoRadial_of_mem_badAnnulusTwo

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
    (hε : ε ≤ (1 / 5 : ℝ)) (hx : x ∈ unitBallBadAnnulusTwo (d := d) ε) :
    Metric.closedBall (sphereTwoRadial x) ε ⊆ sphereTwoControl (d := d) := by
  intro z hz
  have hy : sphereTwoRadial x ∈ Metric.sphere (0 : E) 2 :=
    mem_sphereTwoRadial_of_mem_badAnnulusTwo (d := d) (by linarith) hx
  rw [Metric.mem_sphere, dist_zero_right] at hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  constructor
  · have hlow : ‖z‖ ≥ 2 - ε := by
      have hdist : |‖z‖ - 2| ≤ ε := by
        simpa [hy] using le_trans (abs_norm_sub_norm_le z (sphereTwoRadial x)) hz
      rw [abs_sub_le_iff] at hdist
      linarith [hdist.1]
    linarith
  · have hupp : ‖z‖ ≤ 2 + ε := by
      have hdist : |‖z‖ - 2| ≤ ε := by
        simpa [hy] using le_trans (abs_norm_sub_norm_le z (sphereTwoRadial x)) hz
      rw [abs_sub_le_iff] at hdist
      linarith [hdist.2]
    linarith
end DeGiorgi.SmoothApproximationInternal
