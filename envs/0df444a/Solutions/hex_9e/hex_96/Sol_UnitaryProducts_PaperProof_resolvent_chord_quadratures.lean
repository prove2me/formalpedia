-- Prove2me | solution 1 for UnitaryProducts.PaperProof.resolvent_chord_quadratures
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:36.292221+00:00
-- url     : https://prove2.me/submissions/d77e70bb-d762-4de9-9f66-656f05901b15

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_a3.hex_07.Thm_UnitaryProducts_PaperProof_radius_pos
public import Theorems.hex_f6.hex_16.Thm_UnitaryProducts_PaperProof_square_quadrature
public import Theorems.hex_93.hex_a7.Thm_UnitaryProducts_PaperProof_quadrature_substitution
public import Theorems.hex_a5.hex_fc.Thm_UnitaryProducts_PaperProof_radius_three_halves
public import Theorems.hex_4b.hex_24.Thm_UnitaryProducts_PaperProof_radius_substitution
public import Theorems.hex_8d.hex_4e.Thm_UnitaryProducts_PaperProof_cube_rpow_weighted_quadrature

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∫ u : ℝ in (0 : ℝ)..1,
      ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 2) =
        walkLogSlope w ∧
    (∫ u : ℝ in (0 : ℝ)..1, (2 * u) *
      ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 3) =
        (Real.cos (w / 4))⁻¹ ^ 2 := by
  simp_rw [radius_substitution, inv_pow, ← one_div]
  constructor
  · simp_rw [Real.sq_sqrt (radius_pos hw0 hw _).le]
    rw [(quadrature_substitution w).1]
    exact square_quadrature hw0 hw
  · simp_rw [mul_one_div]
    rw [(quadrature_substitution w).2]
    simp_rw [← radius_three_halves hw0 hw]
    exact cube_rpow_weighted_quadrature hw0 hw
end UnitaryProducts.PaperProof
