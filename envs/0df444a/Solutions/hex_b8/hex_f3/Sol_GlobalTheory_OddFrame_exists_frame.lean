-- Prove2me | solution 1 for GlobalTheory.OddFrame.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:58:18.786837+00:00
-- url     : https://prove2.me/submissions/605a6657-87d9-44ac-8a5b-0ba48dcb3dd5

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPointSlashEvaluationsIndependentGammaStatement
import Definitions.hex_78.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEisensteinSlashNeOutsideGammaStatement
import Definitions.hex_80.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddWeightFrameDetNeZeroStatement
import Definitions.hex_6e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddFrameNotReducesToSmallerOddWeightStatement
import Definitions.hex_8b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesOfDetEvMEqZeroStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesToSmallerOddWeightOfLeadingCoeffMatrixDetStatement
import Definitions.hex_f4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTendstoSlashEvaluationMatrixMulStatement
import Definitions.hex_54.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualOddFrameCuspFormsStatement
import Definitions.hex_2e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrixStatement
import Definitions.hex_bb.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelOneTwelveMulFinrankModularFormLowerBoundStatement
import Definitions.hex_98.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalOfGammaLeStatement
import Definitions.hex_07.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlusMinusCosetRepresentativesTwoMulCardStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumFinrankLevelOneLeFinrankOfFrameStatement
import Definitions.hex_f4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumFinrankLevelOneLeFinrankCuspFormOfFrameStatement
import Definitions.hex_33.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThreeStatement
import Definitions.hex_6f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddWeightModularCuspDimensionLowerBound
import Theorems.hex_6d.hex_31.Thm_GlobalTheory_OddFrame_neg_one_mem_Gamma
import Theorems.hex_56.hex_81.Thm_GlobalTheory_OddFrame_finiteIndex_of_Gamma_le
import Theorems.hex_c7.hex_71.Thm_GlobalTheory_T_exists_dual_oddFrame_cuspForms
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_T_exists_eisenstein_slash_ne_outside_gamma
import Theorems.hex_38.hex_9c.Thm_GlobalTheory_T_exists_oddFrame_not_reducesToSmallerOddWeight
import Theorems.hex_78.hex_6a.Thm_GlobalTheory_T_exists_odd_weight_frame_det_ne_zero
import Theorems.hex_fc.hex_13.Thm_GlobalTheory_T_exists_point_slashEvaluations_independent_gamma
import Theorems.hex_0d.hex_81.Thm_GlobalTheory_T_exists_tendsto_slashEvaluationMatrix_mul
import Theorems.hex_09.hex_98.Thm_GlobalTheory_T_reducesToSmallerOddWeight_of_leadingCoeffMatrix_det_zero
import Theorems.hex_cc.hex_d0.Thm_GlobalTheory_T_tendsto_smul_inv_of_mul_tendsto_invertible_matrix
import Theorems.hex_8b.hex_87.Thm_P2M_GlobalTheory_T_reduces_of_det_evM_eq_zero__ae02636c2874


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution (M : ℕ) (Γ : Subgroup SL(2, ℤ)) (hM : 0 < M) (hΓ : CongruenceSubgroup.Gamma M ≤ Γ)
    (h1 : (-1 : SL(2, ℤ)) ∉ Γ) {r : ℕ} {s : Fin r → SL(2, ℤ)} (hs : IsReps Γ s) :
    ∃ (w : Fin r → ℤ) (F G : Fin r → ℍ → ℂ), (∀ j, Odd (w j) ∧ IsMF Γ (w j) (F j)) ∧
      (∀ τ, (evM s w F τ).det ≠ 0) ∧ (∀ j, IsCF Γ (12 - w j) (G j)) ∧
      ∀ τ, (evM s (fun j => 12 - w j) G τ).det ≠ 0 := by
  have hfi := finiteIndex_of_Gamma_le hM hΓ
  have hM3 : 3 ≤ M := by
    by_contra h
    exact h1 (hΓ (neg_one_mem_Gamma hM (by omega)))
  obtain ⟨τ₀, hτ₀⟩ := GlobalTheory.T.exists_point_slashEvaluations_independent_gamma M hM (GlobalTheory.T.exists_eisenstein_slash_ne_outside_gamma M hM3)
  obtain ⟨w₀, F₀, hF₀, hd₀⟩ := GlobalTheory.T.exists_odd_weight_frame_det_ne_zero M Γ r s τ₀ hM hΓ h1 hs hτ₀
  obtain ⟨w, F, hF, -, hred⟩ := GlobalTheory.T.exists_oddFrame_not_reducesToSmallerOddWeight Γ r s w₀ F₀ hfi hF₀ ⟨τ₀, hd₀⟩
  have hdet : ∀ τ, (evM s w F τ).det ≠ 0 := fun τ h => hred (GlobalTheory.T.reduces_of_det_evM_eq_zero' Γ r s w F τ hs hF h)
  have hlead : (leadM M s w F).det ≠ 0 := fun h => hred (GlobalTheory.T.reducesToSmallerOddWeight_of_leadingCoeffMatrix_det_zero M Γ r s w F hM hΓ hs hF h)
  obtain ⟨U, hU1, hU2⟩ := GlobalTheory.T.exists_tendsto_slashEvaluationMatrix_mul M Γ r s w F hM hΓ hs hF hlead
  obtain ⟨G, hG, hGd⟩ := GlobalTheory.T.exists_dual_oddFrame_cuspForms Γ r s w F h1 hs hF hdet (GlobalTheory.T.tendsto_smul_inv_of_mul_tendsto_invertible_matrix r _ U _ _ hlead hU1 hU2)
  exact ⟨w, F, G, hF, hdet, hG, hGd⟩
end GlobalTheory.OddFrame
