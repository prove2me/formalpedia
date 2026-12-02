-- Prove2me | solution 1 for UnitaryProducts.PaperProof.allSampleCorrectorFamily_end_values
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:27.000392+00:00
-- url     : https://prove2.me/submissions/70a4e00b-1a26-41b3-b888-d23ca4363b82

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_f8.hex_98.Thm_UnitaryProducts_PaperProof_all_grid_mem
public import Theorems.hex_da.hex_48.Thm_UnitaryProducts_PaperProof_canonical_cell_endpoints
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul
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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution (T : ℝ) (N : ℕ) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) {w : ℝ} (hw : w < 2 * π)
    (hwidth : AllSampleWidth T N H hH w) {r : ℤ} (hr : 0 ≤ r ∧ r ≤ (N : ℤ)) :
    let hΩ := Separation.isHermitian_real_smul (hH _ (all_grid_mem hr)) (T / N)
    let E := (periodicCorrectorData ((T / N) • H ((r : ℝ) / N)) hΩ
      ((T / (N : ℝ) ^ 2) • Hd ((r : ℝ) / N))).2.1
    allSampleCorrectorFamily T N H Hd hH r (-(1 / 2)) = E ∧
      allSampleCorrectorFamily T N H Hd hH r (1 / 2) = E := by
  rcases Nat.eq_zero_or_pos d with rfl | hdim
  · have hz (X : Matrix (Fin 0) (Fin 0) ℂ) : X = 0 := Subsingleton.elim _ _
    simp only [hz, and_self]
  letI : NeZero d := ⟨hdim.ne'⟩
  have hw₀ : 0 ≤ w := by simpa using hwidth r hr 0 0
  simp only [allSampleCorrectorFamily, dif_pos hr]
  have hb := canonical_cell_endpoints hw₀ hw
    (Separation.isHermitian_real_smul (hH _ (all_grid_mem hr)) (T / N))
    (hwidth r hr) ((T / (N : ℝ)^2) • Hd ((r : ℝ) / N))
  simpa only [periodicCorrectorData, neg_div] using hb
end UnitaryProducts.PaperProof
