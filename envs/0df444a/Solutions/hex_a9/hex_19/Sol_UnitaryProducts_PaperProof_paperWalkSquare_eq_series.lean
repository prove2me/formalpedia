-- Prove2me | solution 1 for UnitaryProducts.PaperProof.paperWalkSquare_eq_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:50:42.84732+00:00
-- url     : https://prove2.me/submissions/07466e60-8938-461c-b68c-d342d70510f6

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_c5.hex_7d.Thm_UnitaryProducts_walkLogSlope_closed
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    paperWalkSquare w = walk_square w := by
  simp only [paperWalkSquare, walk_square, uniform_c1, uniform_c0,
    paperFrameMult_eq_series hw0 hw, paperFrameMult_deriv_eq_series hw0 hw,
    paperFrameMult_eq_series (le_refl 0) (by positivity : (0 : ℝ) < 2 * π),
    cellConstant_eq_frameBound hw0 hw, ← walkLogSlope_closed hw0 hw]
end UnitaryProducts.PaperProof
