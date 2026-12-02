-- Prove2me | solution 1 for DeGiorgi.unitBallExtension_eq_shellFormula_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:09:18.65052+00:00
-- url     : https://prove2.me/submissions/c00e4b06-33e4-4165-9dfe-f4cba69d34f9

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_53.hex_8d.Thm_DeGiorgi_unitBallCutoff_eq_two_sub_norm_of_mem_outerShell
import Theorems.hex_63.hex_dd.Thm_DeGiorgi_unitBallRetraction_eq_inversion_of_mem_outerShell


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x : E} (hx : x ∈ unitBallOuterShell (d := d)) :
    unitBallExtension (d := d) u x = unitBallShellFormula (d := d) u x := by
  rw [unitBallExtension, unitBallCutoff_eq_two_sub_norm_of_mem_outerShell (d := d) hx,
    unitBallRetraction_eq_inversion_of_mem_outerShell (d := d) hx, unitBallShellFormula]
end DeGiorgi
