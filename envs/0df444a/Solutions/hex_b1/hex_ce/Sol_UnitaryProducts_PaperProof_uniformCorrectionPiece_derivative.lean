-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniformCorrectionPiece_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:57.797938+00:00
-- url     : https://prove2.me/submissions/f648357b-41a2-4526-bdcc-fed92625e15a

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
public import Theorems.hex_52.hex_ce.Thm_UnitaryProducts_Paper_periodicCorrector_zero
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
theorem _root_.solution (T : ℝ) {N : ℕ}
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {j : ℤ} (hj : 0 ≤ j ∧ j ≤ (N : ℤ)) (s : ℝ) :
    HasDerivAt (uniformCorrectionPiece T N H Hd hH j)
      (((N : ℝ) * s - j) • ((T / N) • Hd ((j : ℝ) / N)) -
        I • (T • (H ((j : ℝ) / N) * uniformCorrectionPiece T N H Hd hH j s -
          uniformCorrectionPiece T N H Hd hH j s * H ((j : ℝ) / N)))) s := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · change HasDerivAt (fun u ↦ uniformCorrectionPiece T 0 H Hd hH j u) _ s
    simpa [uniformCorrectionPiece, allSampleCorrectorFamily, dite_apply,
      periodicCorrector_zero] using hasDerivAt_const s (0 : 𝕄)
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine (((allSampleCorrectorFamily_ode T N H Hd hH hj ((N : ℝ) * s - j)).scomp s
    (((hasDerivAt_id s).const_mul (N : ℝ)).sub_const (j : ℝ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [uniformCorrectionPiece, mul_one, smul_sub, smul_mul_assoc, mul_smul_comm,
    smul_comm (N : ℝ) I, smul_smul, pow_two, div_mul_eq_div_div,
    mul_left_comm (N : ℝ), mul_div_cancel₀ _ hn]
end UnitaryProducts.PaperProof
