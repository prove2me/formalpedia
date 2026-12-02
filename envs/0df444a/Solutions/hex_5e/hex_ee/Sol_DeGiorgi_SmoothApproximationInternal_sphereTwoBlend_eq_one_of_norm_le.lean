-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereTwoBlend_eq_one_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:13:00.268526+00:00
-- url     : https://prove2.me/submissions/357ab553-07db-481e-a064-1b8e09a038bf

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
    (hx : ‖x‖ ≤ 2 - ε) :
    sphereTwoBlend (d := d) ε x = 1 := by
  unfold sphereTwoBlend myCutoff
  have hden : 0 < (2 + ε) - (2 - ε) := by linarith
  have hx' : ‖x - 0‖ ≤ 2 - ε := by simpa using hx
  have hone : 1 ≤ ((2 + ε) - ‖x - 0‖) / ((2 + ε) - (2 - ε)) := by
    rw [le_div_iff₀ hden, one_mul]
    linarith
  simpa using Real.smoothTransition.one_of_one_le hone
end DeGiorgi.SmoothApproximationInternal
