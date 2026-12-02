-- Prove2me | solution 1 for UnitaryProducts.PaperProof.canonical_cell_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:26.975277+00:00
-- url     : https://prove2.me/submissions/bc31e812-54a1-41cd-9707-3fce04b1cbf4

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_1a.hex_b9.Thm_UnitaryProducts_PaperProof_lem_cell
public import Theorems.hex_f2.hex_f5.Thm_UnitaryProducts_PaperProof_cell_solution_eq_canonical
public import Theorems.hex_fb.hex_0b.Thm_UnitaryProducts_Dressed_norm_frameExtension_le_center_profile
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_2b.hex_c3.Thm_UnitaryProducts_Paper_frameOp_eq_paper_value
public import Theorems.hex_3f.hex_0d.Thm_UnitaryProducts_Paper_hasSpectralWidth_iff
public import Theorems.hex_5e.hex_61.Thm_UnitaryProducts_Paper_paperFrameOp_eq_series
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 2 * π)
    {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) (τ : ℝ) :
    ‖(periodicCorrectorData Ω hΩ D).2.2 τ‖ ≤
      (frameBound w - frameBound (w / 2) / 2 + τ ^ 2 / 2) * ‖D‖ := by
  obtain ⟨Y, hc, hd, hl, _, hcenter, hgrowth⟩ :=
    lem_cell hw₀ hw hΩ ((hasSpectralWidth_iff hΩ).2 hwidth) D
  rw [paperFrameOp_eq_series hΩ hw hwidth D] at hl
  rw [frameOp_eq_paper_value hΩ hw hwidth D] at hl
  have he := cell_solution_eq_canonical hΩ hc.continuousOn hd hl
  have h0 : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  by_cases hτ : τ ∈ Icc (-1 / 2 : ℝ) (1 / 2)
  · rw [cellConstant_eq_frameBound hw₀ hw] at hcenter
    have hsize := (hgrowth τ hτ).trans (add_le_add hcenter le_rfl)
    rw [he hτ] at hsize
    exact hsize.trans_eq (by ring)
  rw [cellConstant_eq_frameBound hw₀ hw] at hcenter
  rw [he h0] at hcenter
  have hc' : ‖frameExtension Ω D (periodicCorrectorData Ω hΩ D).2.1 (1 / 2)‖ ≤
      (frameBound w - frameBound (w / 2) / 2) * ‖D‖ := by
    simpa only [periodicCorrectorData, exponentialOperators, zero_add] using hcenter
  exact norm_frameExtension_le_center_profile hΩ le_rfl hc' τ
end UnitaryProducts.PaperProof
