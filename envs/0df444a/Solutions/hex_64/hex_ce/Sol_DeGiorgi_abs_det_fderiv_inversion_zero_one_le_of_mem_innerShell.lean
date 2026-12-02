-- Prove2me | solution 1 for DeGiorgi.abs_det_fderiv_inversion_zero_one_le_of_mem_innerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:06:07.194146+00:00
-- url     : https://prove2.me/submissions/7c1f77b9-8765-4f92-94b3-8c45bb2dcd47

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_41.hex_c8.Thm_DeGiorgi_abs_det_fderiv_inversion_zero_one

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
    (hx : x ∈ unitBallInnerShell (d := d)) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| ≤ (2 : ℝ) ^ (2 * d) := by
  rcases hx with ⟨h1, _h2⟩
  have hx0 : x ≠ (0 : E) := by
    intro hx0
    have : 0 < ‖x‖ := by linarith
    simp [hx0] at this
  rw [abs_det_fderiv_inversion_zero_one (d := d) hx0]
  have hnorm_pos : 0 < ‖x‖ := by linarith
  have hbound : (1 / ‖x‖ : ℝ) ≤ 2 := by
    field_simp [hnorm_pos.ne']
    linarith
  calc
    ((1 / ‖x‖) ^ 2) ^ d ≤ (2 ^ 2 : ℝ) ^ d := by
      gcongr
    _ = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul]
end DeGiorgi
