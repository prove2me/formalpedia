-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereTwoBlend_eq_one_of_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:12:56.116718+00:00
-- url     : https://prove2.me/submissions/546f1067-7138-4432-9389-70f8ac064d7c

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_88.hex_fe.Thm_DeGiorgi_myCutoff_eq_one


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
    (hx : x ∈ Metric.ball (0 : E) (2 - ε)) :
    sphereTwoBlend (d := d) ε x = 1 := by
  unfold sphereTwoBlend
  rw [myCutoff_eq_one (x₀ := (0 : E)) (r := 2 - ε) (R := 2 + ε) (by linarith) hx]
end DeGiorgi.SmoothApproximationInternal
