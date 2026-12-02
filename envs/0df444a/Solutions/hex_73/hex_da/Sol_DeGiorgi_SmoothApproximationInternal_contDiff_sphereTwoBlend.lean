-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.contDiff_sphereTwoBlend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:13:41.672867+00:00
-- url     : https://prove2.me/submissions/02cf8ad7-0dfb-4e55-9dce-4468801389b9

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_0e.hex_13.Thm_DeGiorgi_myCutoff_contDiff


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
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    ContDiff ℝ (⊤ : ℕ∞) (sphereTwoBlend (d := d) ε) := by
  unfold sphereTwoBlend
  simpa using
    (myCutoff_contDiff (d := d) (x₀ := (0 : E))
      (r := 2 - ε) (R := 2 + ε) (by linarith) (by linarith))
end DeGiorgi.SmoothApproximationInternal
