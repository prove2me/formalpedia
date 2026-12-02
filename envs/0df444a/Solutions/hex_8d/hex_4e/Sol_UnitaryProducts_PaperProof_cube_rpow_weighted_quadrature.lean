-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cube_rpow_weighted_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:36.322013+00:00
-- url     : https://prove2.me/submissions/c8ce8724-d117-40ac-9e2d-43d60ee074c9

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_c6.hex_1b.Thm_UnitaryProducts_PaperProof_cube_quadrature
public import Theorems.hex_81.hex_c0.Thm_UnitaryProducts_PaperProof_cube_weighted_integral
public import Theorems.hex_a5.hex_fc.Thm_UnitaryProducts_PaperProof_radius_three_halves

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (1 / 2 : ℝ) * (∫ v : ℝ in (-1 : ℝ)..1, (1 + v) / (radius w v) ^ (3 / 2 : ℝ)) =
      1 / Real.cos (w / 4) ^ 2 := by
  simp_rw [radius_three_halves hw0 hw]
  rw [cube_weighted_integral hw0 hw, cube_quadrature hw0 hw]
end UnitaryProducts.PaperProof
