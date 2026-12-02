-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereOneBlend_eq_zero_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:12:54.545906+00:00
-- url     : https://prove2.me/submissions/2e0c0a22-118f-423c-838d-e4917f8b7e20

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore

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
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : ‖x‖ ≤ 1 - ε) :
    sphereOneBlend (d := d) ε x = 0 := by
  unfold sphereOneBlend myCutoff
  have hden : 0 < (1 + ε) - (1 - ε) := by linarith
  have hx' : ‖x - 0‖ ≤ 1 - ε := by simpa using hx
  have hone : 1 ≤ ((1 + ε) - ‖x - 0‖) / ((1 + ε) - (1 - ε)) := by
    rw [le_div_iff₀ hden, one_mul]
    linarith
  have hst : ((1 + ε - ‖x - 0‖) / ((1 + ε) - (1 - ε))).smoothTransition = 1 :=
    Real.smoothTransition.one_of_one_le hone
  have hst' : ((1 + ε - ‖x‖) / (ε + ε)).smoothTransition = 1 := by
    simpa using hst
  simp [hst']
end DeGiorgi.SmoothApproximationInternal
