-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_aestronglyMeasurable_pieceResidual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:41:06.410751+00:00
-- url     : https://prove2.me/submissions/4e795c6e-b1ca-40cf-bdb5-983231dbfcad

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
public import Theorems.hex_97.hex_2f.Thm_UnitaryProducts_PaperProof_contDiff_uniformCorrectionPiece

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
    (hH : IsTimeDepHamiltonian H)
    (hcH : ContinuousOn H (Icc (0 : ℝ) 1)) :
    AEStronglyMeasurable
      (uniformPieceResidual T N H (uniformCorrectionPiece T N H Hd hH))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmH := hcH.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hm (f : ℤ → ℝ → 𝕄) (hf : ∀ j, Continuous (f j)) :
      AEStronglyMeasurable (fun s ↦ f (clock (N * s)) s)
        (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((measurable_from_prod_countable_left (f := fun p ↦ f p.2 p.1)
      (fun j ↦ (hf j).measurable)).comp (measurable_id.prodMk (Int.measurable_floor.comp
        (by fun_prop : Measurable (fun s : ℝ ↦ (N : ℝ) * s + 1 / 2))))).aestronglyMeasurable
  have hq := hm (fun j _ ↦ H ((j : ℝ) / N)) (fun _ ↦ continuous_const)
  have hc := contDiff_uniformCorrectionPiece T N H Hd hH
  have hy := hm _ (fun j ↦ (hc j).continuous)
  have hdy := hm _ (fun j ↦ (hc j).continuous_deriv le_rfl)
  exact ((hmH.const_smul T).sub (hq.const_smul T)).sub hdy |>.sub
    (((hmH.mul hy).sub (hy.mul hq)).const_smul T |>.const_smul I)
end UnitaryProducts.PaperProof
