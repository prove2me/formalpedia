-- Prove2me | solution 1 for UnitaryProducts.PaperProof.contDiff_uniformCorrectionPiece
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:15.760758+00:00
-- url     : https://prove2.me/submissions/c64c7e63-70ac-48b1-8e22-b8dab997b2c4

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
public import Theorems.hex_67.hex_e5.Thm_UnitaryProducts_PaperProof_allSampleCorrectorFamily_ode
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
    (hH : IsTimeDepHamiltonian H) (j : ℤ) :
    ContDiff ℝ 1 (uniformCorrectionPiece T N H Hd hH j) := by
  refine ContDiff.comp ?_ ((contDiff_const.mul contDiff_id).sub contDiff_const)
  by_cases hj : 0 ≤ j ∧ j ≤ (N : ℤ)
  · have hd := allSampleCorrectorFamily_ode T N H Hd hH hj
    refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
    rw [funext fun t ↦ (hd t).deriv]
    have hc := (show Differentiable ℝ _ from fun t ↦ (hd t).differentiableAt).continuous
    fun_prop
  · simpa only [allSampleCorrectorFamily, dif_neg hj] using contDiff_const (c := (0 : 𝕄))
end UnitaryProducts.PaperProof
