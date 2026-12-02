-- Prove2me | solution 1 for DeGiorgi.unitBallRetraction_eq_inversion_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:03:55.816294+00:00
-- url     : https://prove2.me/submissions/70c05ee2-e8b2-4640-bdbf-5bfb0af3c85c

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Theorems.hex_9f.hex_a5.Thm_DeGiorgi_unitBallRetraction_eq_smul_of_annulus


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
    unitBallRetraction (d := d) x = EuclideanGeometry.inversion (0 : E) 1 x := by
  rcases hx with ⟨h1, h2⟩
  rw [unitBallRetraction_eq_smul_of_annulus (d := d) h1 h2, EuclideanGeometry.inversion]
  simp [dist_eq_norm, div_eq_mul_inv]
end DeGiorgi
