-- Prove2me | solution 1 for DeGiorgi.inversion_mem_unitBallInnerShell_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:05:04.485414+00:00
-- url     : https://prove2.me/submissions/bc6bc1e2-b010-4b1d-9dea-8a81506746f1

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_7b.hex_84.Thm_DeGiorgi_mem_unitBallInnerShell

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
    EuclideanGeometry.inversion (0 : E) 1 x ∈ unitBallInnerShell (d := d) := by
  rcases hx with ⟨h1, h2⟩
  rw [mem_unitBallInnerShell]
  constructor
  · have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one h1
    rw [← dist_zero_right (EuclideanGeometry.inversion (0 : E) 1 x),
      EuclideanGeometry.dist_inversion_center (c := (0 : E)) (x := x) (R := (1 : ℝ)),
      dist_zero_right]
    field_simp [hxpos.ne']
    linarith
  · have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one h1
    rw [← dist_zero_right (EuclideanGeometry.inversion (0 : E) 1 x),
      EuclideanGeometry.dist_inversion_center (c := (0 : E)) (x := x) (R := (1 : ℝ)),
      dist_zero_right]
    field_simp [hxpos.ne']
    linarith
end DeGiorgi
