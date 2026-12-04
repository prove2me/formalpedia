-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.M1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:20:04.685198+00:00
-- url     : https://prove2.me/submissions/ed1f9d4e-8efa-4ab0-ace1-a70b24010548

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_aa.hex_95.Thm_Formalism_FourierDecayAlt_P_PBH_qX
import Theorems.hex_af.hex_05.Thm_Formalism_FourierDecayAlt_P_PBH_qE
import Theorems.hex_1a.hex_e8.Thm_Formalism_FourierDecayAlt_P_PBH_qV
import Theorems.hex_2a.hex_07.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_qE__797e151f2fa5
import Theorems.hex_f1.hex_66.Thm_Formalism_FourierDecayAlt_P_PBH_qS
import Theorems.hex_c6.hex_91.Thm_Formalism_FourierDecayAlt_P_PBH_cH_E
import Theorems.hex_53.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBH_cH_V
import Theorems.hex_8c.hex_98.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_cH_E__fddf6a8910f5
import Theorems.hex_bf.hex_32.Thm_Formalism_FourierDecayAlt_P_PBH_cHc
import Theorems.hex_6e.hex_42.Thm_Formalism_FourierDecayAlt_P_PBH_lhs_form
import Theorems.hex_26.hex_30.Thm_Formalism_FourierDecayAlt_P_PBH_rhs_form
import Theorems.hex_ce.hex_8e.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_star_uu__910bd8d75f41
import Theorems.hex_02.hex_40.Thm_Formalism_FourierDecayAlt_P_PBH_cXH_zero
import Theorems.hex_8c.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBH_cXH_succ
import Theorems.hex_47.hex_e2.Thm_Formalism_FourierDecayAlt_P_PBH_cXHcX_00
import Theorems.hex_42.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBH_cXHcX_0s
import Theorems.hex_c1.hex_7c.Thm_Formalism_FourierDecayAlt_P_PBH_hermitian_form_column_succ_zero
import Theorems.hex_bc.hex_4f.Thm_Formalism_FourierDecayAlt_P_PBH_cXHcX_ss
import Theorems.hex_a5.hex_44.Thm_Formalism_FourierDecayAlt_P_PBH_dlt_apply
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_PBH_skewOf_XC
import Theorems.hex_73.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBH_block_two_apply_castSucc_castSucc
import Theorems.hex_b0.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBH_block_two_apply_castSucc_last
import Theorems.hex_92.hex_14.Thm_Formalism_FourierDecayAlt_P_PBH_block_two_apply_last_castSucc
import Theorems.hex_6b.hex_88.Thm_Formalism_FourierDecayAlt_P_PBH_block_two_apply_last_last
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_PBH_qmul_cs
import Theorems.hex_2e.hex_14.Thm_Formalism_FourierDecayAlt_P_PBH_qmul_last
import Theorems.hex_e0.hex_1f.Thm_Formalism_FourierDecayAlt_P_PBH_conj_inverse_block_apply
import Theorems.hex_cb.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBH_radical_unipotent_rank_one_apply
import Theorems.hex_85.hex_c2.Thm_Formalism_FourierDecayAlt_P_PBH_rc_E
import Theorems.hex_69.hex_37.Thm_Formalism_FourierDecayAlt_P_PBH_rc_V
import Theorems.hex_1b.hex_94.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_rc_E__6f86762236a2
import Theorems.hex_e2.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBH_radical_unipotent_first_basis_eq_one
import Theorems.hex_fd.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBH_radical_unipotent_first_middle
import Theorems.hex_c4.hex_fd.Thm_Formalism_FourierDecayAlt_P_PBH_radical_unipotent_first_last
import Theorems.hex_f2.hex_9d.Thm_Formalism_FourierDecayAlt_P_PBH_radical_unipotent_middle_last
import Theorems.hex_74.hex_50.Thm_Formalism_FourierDecayAlt_P_PBH_reversed_adjoint_block_apply
import Theorems.hex_aa.hex_31.Thm_Formalism_FourierDecayAlt_P_PBH_W_apply
import Theorems.hex_d5.hex_4b.Thm_Formalism_FourierDecayAlt_P_PBH_star_first_coordinate_eq
import Theorems.hex_73.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBH_first_coordinate_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ff.hex_5c.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_castM_apply
import Theorems.hex_29.hex_6e.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_lhs_form
import Theorems.hex_dd.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_rhs_form
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_00.hex_d9.Thm_Formalism_FourierDecayAlt_P_Ux2_mat_ext_eB
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply
import Theorems.hex_b6.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Split_rev_castSucc__6e0180a4ae74
import Theorems.hex_69.hex_51.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Split_rev_last__ec8895d850a3
import Theorems.hex_e7.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Split_rev_succ__c2781edb4d2c
import Theorems.hex_ea.hex_6e.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Split_rev_zero__33471e206491
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split

namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) :
    D.castM (hs' k j ρ) (U.embG k j (1 + ρ) (U.Rn k 1 ρ y) * U.Rn k j (1 + ρ) x) =
      U.muP k (j + 1) ρ (qL x) * U.Rn k (j + 1) ρ (XC x y) := by
  rw [lhs_form, rhs_form, skewOf_XC]
  apply Ux2.mat_ext_eB (k := k) (j := j + 1) (ρ := ρ)
  intro p q
  rw [castM_apply]
  rcases p with ((a | v) | b) <;> rcases q with ((a' | v') | b')
  ·
    cases a using Fin.lastCases with
    | last =>
      cases a' using Fin.lastCases with
      | last => simp only [qE]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); rw [radical_unipotent_first_basis_eq_one, qL, block_two_apply_last_last]; rfl
      | cast a' => simp only [qE, qX]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp [qL, block_two_apply_last_castSucc]
    | cast a =>
      cases a' using Fin.lastCases with
      | last =>
        simp only [qX, qE]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
        rw [reversed_adjoint_block_apply, cH_E, qL, block_two_apply_castSucc_last]
        simp [aC, Matrix.conjTranspose_apply]
      | cast a' => simp only [qX]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp [qL, block_two_apply_castSucc_castSucc]
  ·
    cases a using Fin.lastCases with
    | last =>
      simp only [qE, qV]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
      rw [radical_unipotent_first_middle, qmul_last, reversed_adjoint_block_apply, rev_last', cXH_zero]
    | cast a =>
      simp only [qX, qV]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
      rw [reversed_adjoint_block_apply, cH_V, qmul_cs, reversed_adjoint_block_apply, reversed_adjoint_block_apply, rev_castSucc', rev_last', cXH_succ, cXH_zero]
      simp [aC] <;> ring
  ·
    cases a using Fin.lastCases with
    | last =>
      cases b' using Fin.cases with
      | zero =>
        simp only [qE, qE']; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
        rw [radical_unipotent_first_last, qmul_last, W_apply, rev_last', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cXHcX_00]
        simp [SX]
      | succ b' =>
        simp only [qE, qS]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
        rw [rc_E, qmul_last, W_apply, rev_last', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cXHcX_0s]
        simp only [SX, Fin.cases_zero, Fin.cases_succ, first_coordinate_apply]
        ring
    | cast a =>
      cases b' using Fin.cases with
      | zero =>
        simp only [qX, qE']; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
        rw [reversed_adjoint_block_apply, cH_E', qmul_cs, W_apply, W_apply, rev_castSucc', rev_last']
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cXHcX_00, hermitian_form_column_succ_zero, SX, Fin.cases_zero,
          Fin.cases_succ, star_first_coordinate_eq, aC, star_neg]
        ring
      | succ b' =>
        simp only [qX, qS]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
        rw [W_apply, qmul_cs, W_apply, W_apply, rev_castSucc', rev_last']
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cHc, cXHcX_0s, cXHcX_ss, SX, Fin.cases_zero,
          Fin.cases_succ, first_coordinate_apply, dlt_apply, aC, star_neg, star_uu']
        ring
  ·
    cases a' using Fin.lastCases with
    | last => simp only [qV, qE]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp [radical_unipotent_rank_one_apply]
    | cast a' => simp only [qV, qX]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp
  ·
    simp only [qV]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp [radical_unipotent_rank_one_apply]
  ·
    cases b' using Fin.cases with
    | zero => simp only [qV, qE']; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); rw [radical_unipotent_middle_last]; rfl
    | succ b' => simp only [qV, qS]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); rw [rc_V]; rfl
  ·
    cases b using Fin.cases with
    | zero =>
      cases a' using Fin.lastCases with
      | last => simp only [qE', qE]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp [radical_unipotent_rank_one_apply]
      | cast a' => simp only [qE', qX]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp
    | succ b =>
      cases a' using Fin.lastCases with
      | last => simp only [qS, qE]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp
      | cast a' => simp only [qS, qX]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp
  ·
    cases b using Fin.cases with
    | zero => simp only [qE', qV]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp [radical_unipotent_rank_one_apply]
    | succ b => simp only [qS, qV]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); simp
  ·
    cases b using Fin.cases with
    | zero =>
      cases b' using Fin.cases with
      | zero => simp only [qE']; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); rw [conj_inverse_block_apply, rev_zero', block_two_apply_last_last]; simp [radical_unipotent_rank_one_apply]
      | succ b' =>
        simp only [qE', qS]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
        rw [rc_E', conj_inverse_block_apply, rev_zero', rev_succ', block_two_apply_last_castSucc]
        simp [aC]
    | succ b =>
      cases b' using Fin.cases with
      | zero => simp only [qS, qE']; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]); rw [conj_inverse_block_apply, rev_zero', rev_succ', block_two_apply_castSucc_last]; simp
      | succ b' =>
        simp only [qS]; (simp only [Ux3.block3_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr])
        rw [conj_inverse_block_apply, rev_succ', rev_succ', block_two_apply_castSucc_castSucc]
        simp [Matrix.one_apply, Fin.rev_inj]
end Formalism.FourierDecayAlt.P.PBH
