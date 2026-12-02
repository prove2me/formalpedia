-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereOneBlend_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:14:20.644153+00:00
-- url     : https://prove2.me/submissions/871cc3f7-df80-404b-bad2-6b57df192135

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_e1.hex_fd.Thm_DeGiorgi_myCutoff_le_one
import Theorems.hex_6f.hex_8b.Thm_DeGiorgi_myCutoff_nonneg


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
theorem _root_.solution {ε : ℝ} {x : E} :
    0 ≤ sphereOneBlend (d := d) ε x := by
  unfold sphereOneBlend
  linarith [myCutoff_nonneg (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε) x,
    myCutoff_le_one (x₀ := (0 : E)) (r := 1 - ε) (R := 1 + ε) x]
end DeGiorgi.SmoothApproximationInternal
