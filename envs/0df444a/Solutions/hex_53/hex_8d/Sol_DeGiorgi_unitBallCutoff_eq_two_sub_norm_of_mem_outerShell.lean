-- Prove2me | solution 1 for DeGiorgi.unitBallCutoff_eq_two_sub_norm_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:05:07.181171+00:00
-- url     : https://prove2.me/submissions/2aeefe91-0870-4c11-a04d-b8c5d84507c9

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallCutoff (d := d) x = 2 - ‖x‖ := by
  rcases hx with ⟨h1, h2⟩
  unfold unitBallCutoff
  have hleft : 2 - ‖x‖ ≤ 1 := by linarith
  have hright : 0 ≤ 2 - ‖x‖ := by linarith
  rw [max_eq_left hright, min_eq_right hleft]
end DeGiorgi
