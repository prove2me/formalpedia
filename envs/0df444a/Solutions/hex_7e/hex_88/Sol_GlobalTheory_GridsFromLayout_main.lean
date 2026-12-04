-- Prove2me | solution 1 for GlobalTheory.GridsFromLayout.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:08:44.194749+00:00
-- url     : https://prove2.me/submissions/3ecf05fd-db89-42d8-8b21-e641359bce89

import Mathlib
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveGridLiftGridOfLayoutNormaliserBound
import Theorems.hex_f7.hex_66.Thm_GlobalTheory_GridsFromLayout_cutWord_iff
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_49.hex_94.Thm_Formalism_FourierDecayAlt_P_PBD_cutWord_iff
import Theorems.hex_7a.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBD_minusW_eq
import Theorems.hex_ab.hex_49.Thm_Formalism_FourierDecayAlt_P_PBD_plusW_eq
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_d6.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x2_coe_phi
import Theorems.hex_05.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding
import Theorems.hex_a1.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding_mul
import Theorems.hex_0c.hex_25.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_map
import Theorems.hex_a7.hex_ba.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_mul_levi_embedding
import Theorems.hex_f4.hex_7a.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding
import Theorems.hex_cf.hex_3f.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding_mul
import Theorems.hex_57.hex_92.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_map
import Theorems.hex_69.hex_5c.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_mul_levi_embedding
import Theorems.hex_ce.hex_ff.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding
import Theorems.hex_16.hex_fb.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding_mul
import Theorems.hex_35.hex_ab.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_map
import Theorems.hex_88.hex_3e.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_mul_levi_embedding
import Theorems.hex_32.hex_cb.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding
import Theorems.hex_25.hex_9d.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding_mul
import Theorems.hex_14.hex_77.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_map
import Theorems.hex_1f.hex_f2.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_mul_levi_embedding
import Theorems.hex_fa.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding
import Theorems.hex_e8.hex_47.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding_mul
import Theorems.hex_b9.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_map
import Theorems.hex_c1.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_mul_levi_embedding
import Theorems.hex_59.hex_24.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding
import Theorems.hex_b4.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding_mul
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_map
import Theorems.hex_26.hex_71.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_mul_levi_embedding
import Theorems.hex_7a.hex_5d.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding
import Theorems.hex_35.hex_15.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding_mul
import Theorems.hex_75.hex_e4.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_map
import Theorems.hex_f7.hex_12.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_mul_levi_embedding
import Theorems.hex_ef.hex_48.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding
import Theorems.hex_f4.hex_80.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding_mul
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_map
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_mul_levi_embedding
import Theorems.hex_23.hex_ad.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding
import Theorems.hex_f4.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding_mul
import Theorems.hex_0f.hex_d6.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_map
import Theorems.hex_93.hex_2c.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_mul_levi_embedding
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_7e.hex_f9.Thm_Formalism_FourierDecayAlt_P_TBBx5_minusW_eq
import Theorems.hex_69.hex_74.Thm_Formalism_FourierDecayAlt_P_TBBx5_plusW_eq
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x2.coe_phi
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos


section
namespace GlobalTheory.GridsFromLayout
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
open Finset in
private theorem two_lt_abs_sub_sub_of_five_le_of_abs_le_two {g b c : ℝ} (h : 5 ≤ |g - b|) (hc : |c| ≤ 2) :
    2 < |g - b - c| := by
  have := abs_sub_abs_le_abs_sub (g - b) c
  linarith
open Finset in
private theorem one_add_inv_pos_and_le_of_five_le_abs {x : ℝ} (hx : 5 ≤ |x|) : 0 < 1 + x⁻¹ ∧ 1 ≤ 5 / 4 * (1 + x⁻¹) := by
  have hx0 : x ≠ 0 := by intro h; rw [h, abs_zero] at hx; norm_num at hx
  have hinv : |x⁻¹| ≤ 1 / 5 := by
    rw [abs_inv, one_div]; exact inv_anti₀ (by norm_num) hx
  have := abs_le.1 hinv
  constructor <;> nlinarith [this.1, this.2]
open Finset in
private theorem exists_qw_eq_mul_pos_real_of_five_le_dist {S : Type} (q : ℂ → ℂ) (y : ℝ) :
    ∀ u : List (_root_.Formalism.FourierDecayAlt.Wd.Letter ℂ S), (∀ l ∈ u, ∃ t : ℝ, l.pt = t ∧ (l.plus = true → 5 ≤ |y - t|) ∧
      (l.plus = false → 5 ≤ |t - 1 - y|)) →
      ∃ ρ : ℝ, 0 < ρ ∧ 1 ≤ (5 / 4 : ℝ) ^ u.length * ρ ∧ _root_.Formalism.FourierDecayAlt.Wd.qw q u (y : ℂ) = q y * ρ
  | [], _ => ⟨1, one_pos, by simp, by simp [_root_.Formalism.FourierDecayAlt.Wd.qw]⟩
  | l :: w, h => by
    obtain ⟨ρ, hρ, hρ1, hρeq⟩ := exists_qw_eq_mul_pos_real_of_five_le_dist q y w (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    obtain ⟨t, ht, hplus, hminus⟩ := h l (List.mem_cons_self)
    cases hl : l.plus
    · obtain ⟨f0, f1⟩ := one_add_inv_pos_and_le_of_five_le_abs (hminus hl)
      refine ⟨ρ * (1 + (t - 1 - y)⁻¹), mul_pos hρ f0, ?_, ?_⟩
      · rw [List.length_cons, pow_succ]
        nlinarith [mul_le_mul hρ1 f1 zero_le_one (by positivity)]
      · have hz : (t : ℂ) - y - 1 ≠ 0 := by
          have : t - 1 - y ≠ 0 := by intro h0; have := hminus hl; rw [h0, abs_zero] at this; norm_num at this
          exact_mod_cast (show (t : ℝ) - y - 1 ≠ 0 by intro h1; apply this; linarith)
        have hz' : (t : ℂ) - 1 - y ≠ 0 := by
          intro h1; apply hz; linear_combination h1
        simp only [_root_.Formalism.FourierDecayAlt.Wd.qw, hl, Bool.false_eq_true, if_false, hρeq, ht]
        push_cast
        rw [show (t : ℂ) - 1 - y = (t : ℂ) - y - 1 by ring]
        field_simp
        ring
    · obtain ⟨f0, f1⟩ := one_add_inv_pos_and_le_of_five_le_abs (hplus hl)
      refine ⟨ρ * (1 + (y - t)⁻¹), mul_pos hρ f0, ?_, ?_⟩
      · rw [List.length_cons, pow_succ]
        nlinarith [mul_le_mul hρ1 f1 zero_le_one (by positivity)]
      · have hz : (y : ℂ) - t ≠ 0 := by
          have : y - t ≠ 0 := by intro h0; have := hplus hl; rw [h0, abs_zero] at this; norm_num at this
          exact_mod_cast this
        simp only [_root_.Formalism.FourierDecayAlt.Wd.qw, hl, if_true, hρeq, ht]
        push_cast
        field_simp
open Finset in
private theorem sum_abs_lagCo_le_one_of_five_separated {d : ℕ} (y : Fin (d + 1) → ℝ)
    (hy : ∀ i j, i ≠ j → 5 ≤ |y i - y j|) : ∑ j, |_root_.Formalism.FourierDecayAlt.F7.lagCo y j| ≤ 1 := by
  have key : ∀ n : ℕ, n + 1 ≤ 5 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have h1 : ∀ j, |_root_.Formalism.FourierDecayAlt.F7.lagCo y j| ≤ (1 / 5 : ℝ) ^ d := by
    intro j
    unfold _root_.Formalism.FourierDecayAlt.F7.lagCo
    rw [Finset.abs_prod]
    calc ∏ i ∈ Finset.univ.erase j, |(y j - y i)⁻¹| ≤ ∏ i ∈ Finset.univ.erase j, (1 / 5 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i hi => by
            rw [abs_inv, one_div]
            exact inv_anti₀ (by norm_num) (hy j i (Finset.ne_of_mem_erase hi).symm))
      _ = (1 / 5) ^ d := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel]
  have h2 : ((d : ℝ) + 1) ≤ 5 ^ d := by exact_mod_cast key d
  calc ∑ j, |_root_.Formalism.FourierDecayAlt.F7.lagCo y j| ≤ ∑ _j : Fin (d + 1), (1 / 5 : ℝ) ^ d := Finset.sum_le_sum fun j _ => h1 j
    _ = ((d : ℝ) + 1) / 5 ^ d := by simp [div_eq_mul_inv]
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
open Finset in
private theorem exists_grid_of_layout_lemma {P : _root_.Formalism.FourierDecayAlt.M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
    [FiniteDimensional ℂ Wq] (p : _root_.Formalism.FourierDecayAlt.KB.Pl P Wp Wq) (nn : ℝ → ℝ) (Y : Finset ℝ) (Λ Λ₀ : ℝ) (K N : ℕ)
    (hnn : ∀ y, 0 < nn y) (hsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 5 ≤ |y - y'|)
    (hcard : N * (2 * P.r + 1) ≤ Y.card)
    (hcut : ∀ y ∈ Y, _root_.Formalism.FourierDecayAlt.I.OnCut P.u P.u' p.l0 y ∧ _root_.Formalism.FourierDecayAlt.I.OnCut P.u P.u' p.l0 (y + 1))
    (hq : ∀ y ∈ Y, nn y * nn (y + 1) ≤ Λ₀ ^ 2 * (_root_.Formalism.FourierDecayAlt.M.qC P (y : ℂ)).re) (hΛ : 0 ≤ Λ)
    (hΛ₀ : Λ₀ ^ 2 * (5 / 4 : ℝ) ^ N ≤ Λ ^ 2) (d : ℕ) (hd : d ≤ 2 * P.r) (w : List _root_.Formalism.FourierDecayAlt.C.Letter)
    (hw : _root_.Formalism.FourierDecayAlt.TBB.AdmW P p.l0 Y w) (hlen : w.length + K ≤ N) : ∃ grid, _root_.Formalism.FourierDecayAlt.P.TBBx5.GridOK p nn Y Λ K w d grid := by
  classical
  unfold _root_.Formalism.FourierDecayAlt.TBB.AdmW at hw
  obtain ⟨hwcut, hwY⟩ := hw
  rw [_root_.Formalism.FourierDecayAlt.P.PBD.cutWord_iff] at hwcut
  obtain ⟨hwon, hwpair⟩ := hwcut
  let base : _root_.Formalism.FourierDecayAlt.C.Letter → ℝ := fun l => if l.1 = true then l.2 else l.2 - 1
  have hbase : ∀ l ∈ w, base l ∈ Y ∧ (l.2 = base l ∨ l.2 = base l + 1) := by
    intro l hl
    obtain ⟨y', hy', h | h⟩ := hwY l hl
    · subst h; simp [base, hy']
    · subst h; simp [base, hy']
  set B := (w.map base).toFinset with hB
  set Y' := Y \ B with hY'
  have hBcard : B.card ≤ w.length := by
    rw [hB]; exact (List.toFinset_card_le _).trans (by simp)
  have hY'card : K * (d + 1) ≤ Y'.card := by
    have h1 : Y.card - B.card ≤ Y'.card := by rw [hY']; exact Finset.le_card_sdiff B Y
    have h2 : K * (d + 1) ≤ K * (2 * P.r + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : K * (2 * P.r + 1) + (N - K) ≤ N * (2 * P.r + 1) := by
      obtain ⟨m, hm⟩ : ∃ m, N = K + m := ⟨N - K, by omega⟩
      rw [hm, Nat.add_sub_cancel_left, Nat.add_mul]
      have : m ≤ m * (2 * P.r + 1) := Nat.le_mul_of_pos_right m (by omega)
      omega
    omega
  obtain ⟨e⟩ : Nonempty (Fin K × Fin (d + 1) ↪ Y') := Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_prod, Fintype.card_fin] using hY'card)
  let grid : Fin K → Fin (d + 1) → ℝ := fun a i => (e (a, i) : ℝ)
  have hgY' : ∀ a i, grid a i ∈ Y' := fun a i => (e (a, i)).2
  have hgY : ∀ a i, grid a i ∈ Y := fun a i => (Finset.mem_sdiff.1 (hgY' a i)).1
  have hgB : ∀ a i, grid a i ∉ B := fun a i => (Finset.mem_sdiff.1 (hgY' a i)).2
  have hginj : ∀ a i b j, grid a i = grid b j → (a, i) = (b, j) := fun a i b j h =>
    e.injective (Subtype.ext h)
  have hfar : ∀ a i, ∀ l ∈ w, 5 ≤ |grid a i - base l| := by
    intro a i l hl
    refine hsep _ (hgY a i) _ (hbase l hl).1 ?_
    intro h
    apply hgB a i
    rw [hB, List.mem_toFinset, h]
    exact List.mem_map_of_mem hl
  unfold _root_.Formalism.FourierDecayAlt.P.TBBx5.GridOK
  refine ⟨grid, fun a i j h => (Prod.mk.inj (hginj a i a j h)).2, hgY, ?_, ?_⟩
  · intro n
    have hys : _root_.Formalism.FourierDecayAlt.P.TBBx5.ysOf grid n = List.ofFn fun a => grid a (n a) := rfl
    have hpair : List.Pairwise (fun y y' => 2 < |y - y'|) (_root_.Formalism.FourierDecayAlt.P.TBBx5.ysOf grid n) := by
      rw [hys, List.pairwise_ofFn]
      intro a b hab
      have hne : grid a (n a) ≠ grid b (n b) := fun h => (ne_of_lt hab) (Prod.mk.inj (hginj _ _ _ _ h)).1
      have := hsep _ (hgY _ _) _ (hgY _ _) hne
      linarith
    have hmem : ∀ y ∈ _root_.Formalism.FourierDecayAlt.P.TBBx5.ysOf grid n, ∃ a, y = grid a (n a) := by
      rw [hys]
      intro y hy
      obtain ⟨a, ha⟩ := List.mem_ofFn.1 hy
      exact ⟨a, ha.symm⟩
    refine ⟨?_, ?_, hpair⟩
    · rw [_root_.Formalism.FourierDecayAlt.P.PBD.cutWord_iff, _root_.Formalism.FourierDecayAlt.P.TBBx5.plusW_eq]
      constructor
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨a, rfl⟩ := hmem y hy
          exact (hcut _ (hgY _ _)).1
        · exact hwon x hx
      · rw [List.pairwise_append]
        refine ⟨?_, hwpair, ?_⟩
        · rw [List.pairwise_map]; exact hpair
        · intro x hx l hl
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨a, rfl⟩ := hmem y hy
          have h5 := hfar a (n a) l hl
          rcases (hbase l hl).2 with h | h
          · rw [h, show grid a (n a) - base l = grid a (n a) - base l - 0 by ring]
            exact two_lt_abs_sub_sub_of_five_le_of_abs_le_two h5 (by norm_num)
          · rw [h, show grid a (n a) - (base l + 1) = grid a (n a) - base l - 1 by ring]
            exact two_lt_abs_sub_sub_of_five_le_of_abs_le_two h5 (by norm_num)
    · rw [_root_.Formalism.FourierDecayAlt.P.PBD.cutWord_iff, _root_.Formalism.FourierDecayAlt.P.TBBx5.minusW_eq]
      constructor
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨a, rfl⟩ := hmem y hy
          exact (hcut _ (hgY _ _)).2
        · exact hwon x hx
      · rw [List.pairwise_append]
        refine ⟨?_, hwpair, ?_⟩
        · rw [List.pairwise_map]
          exact hpair.imp fun {y y'} h => by simpa [show y + 1 - (y' + 1) = y - y' by ring] using h
        · intro x hx l hl
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain ⟨a, rfl⟩ := hmem y hy
          have h5 := hfar a (n a) l hl
          rcases (hbase l hl).2 with h | h
          · rw [h, show grid a (n a) + 1 - base l = grid a (n a) - base l - (-1) by ring]
            exact two_lt_abs_sub_sub_of_five_le_of_abs_le_two h5 (by norm_num)
          · rw [h, show grid a (n a) + 1 - (base l + 1) = grid a (n a) - base l - 0 by ring]
            exact two_lt_abs_sub_sub_of_five_le_of_abs_le_two h5 (by norm_num)
  · have hposition_len : (_root_.Formalism.FourierDecayAlt.D.positionted w).length = w.length := by unfold _root_.Formalism.FourierDecayAlt.D.positionted; simp
    have hF : ∀ y ∈ Y, y ∉ B → 0 ≤ nn y * nn (y + 1) / (_root_.Formalism.FourierDecayAlt.Wd.qw (_root_.Formalism.FourierDecayAlt.M.qC P) (_root_.Formalism.FourierDecayAlt.D.positionted w) (y : ℂ)).re ∧
        nn y * nn (y + 1) / (_root_.Formalism.FourierDecayAlt.Wd.qw (_root_.Formalism.FourierDecayAlt.M.qC P) (_root_.Formalism.FourierDecayAlt.D.positionted w) (y : ℂ)).re ≤ Λ ^ 2 := by
      intro y hy hyB
      have hcond : ∀ l ∈ _root_.Formalism.FourierDecayAlt.D.positionted w, ∃ t : ℝ, l.pt = t ∧ (l.plus = true → 5 ≤ |y - t|) ∧
          (l.plus = false → 5 ≤ |t - 1 - y|) := by
        intro l hl
        unfold _root_.Formalism.FourierDecayAlt.D.positionted at hl
        obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hl
        have hla : w.get a ∈ w := List.get_mem w a
        have hfar' : 5 ≤ |y - base (w.get a)| := by
          refine hsep _ hy _ (hbase _ hla).1 ?_
          intro h
          apply hyB
          rw [hB, List.mem_toFinset, h]
          exact List.mem_map_of_mem hla
        refine ⟨(w.get a).2, rfl, fun hp => ?_, fun hm => ?_⟩
        · have hp' : (w.get a).1 = true := hp
          have : base (w.get a) = (w.get a).2 := if_pos hp'
          rw [this] at hfar'
          exact hfar'
        · have hm' : (w.get a).1 = false := hm
          have : base (w.get a) = (w.get a).2 - 1 := if_neg (by rw [hm']; decide)
          rw [this, abs_sub_comm] at hfar'
          exact hfar'
      obtain ⟨ρ, hρ, hρ1, hρeq⟩ := exists_qw_eq_mul_pos_real_of_five_le_dist (_root_.Formalism.FourierDecayAlt.M.qC P) y (_root_.Formalism.FourierDecayAlt.D.positionted w) hcond
      rw [hposition_len] at hρ1
      have hre : (_root_.Formalism.FourierDecayAlt.Wd.qw (_root_.Formalism.FourierDecayAlt.M.qC P) (_root_.Formalism.FourierDecayAlt.D.positionted w) (y : ℂ)).re = (_root_.Formalism.FourierDecayAlt.M.qC P (y : ℂ)).re * ρ := by
        rw [hρeq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hnum : 0 < nn y * nn (y + 1) := mul_pos (hnn _) (hnn _)
      have hqy := hq y hy
      have hqpos : 0 < (_root_.Formalism.FourierDecayAlt.M.qC P (y : ℂ)).re := by
        by_contra hle
        push_neg at hle
        nlinarith [sq_nonneg Λ₀]
      rw [hre]
      have hden : 0 < (_root_.Formalism.FourierDecayAlt.M.qC P (y : ℂ)).re * ρ := mul_pos hqpos hρ
      refine ⟨div_nonneg hnum.le hden.le, ?_⟩
      rw [div_le_iff₀ hden]
      have hpow : (5 / 4 : ℝ) ^ w.length ≤ (5 / 4) ^ N :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : Λ₀ ^ 2 ≤ Λ ^ 2 * ρ := by
        have : Λ₀ ^ 2 ≤ Λ₀ ^ 2 * ((5 / 4 : ℝ) ^ w.length * ρ) := le_mul_of_one_le_right (sq_nonneg _) hρ1
        nlinarith [sq_nonneg Λ₀, mul_le_mul_of_nonneg_right hpow hρ.le]
      nlinarith
    have hterm : ∀ n : Fin K → Fin (d + 1), √((List.map nn (_root_.Formalism.FourierDecayAlt.P.TBBx5.ysOf grid n)).prod *
        (List.map (fun y => nn (y + 1)) (_root_.Formalism.FourierDecayAlt.P.TBBx5.ysOf grid n)).prod /
        (List.map (fun y : ℝ => (_root_.Formalism.FourierDecayAlt.Wd.qw (_root_.Formalism.FourierDecayAlt.M.qC P) (_root_.Formalism.FourierDecayAlt.D.positionted w) (y : ℂ)).re) (_root_.Formalism.FourierDecayAlt.P.TBBx5.ysOf grid n)).prod) ≤ Λ ^ K := by
      intro n
      have hys : _root_.Formalism.FourierDecayAlt.P.TBBx5.ysOf grid n = List.ofFn fun a => grid a (n a) := rfl
      rw [hys]
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      calc _ ≤ √(∏ _a : Fin K, Λ ^ 2) := Real.sqrt_le_sqrt (Finset.prod_le_prod
              (fun a _ => (hF _ (hgY a (n a)) (hgB a (n a))).1)
              (fun a _ => (hF _ (hgY a (n a)) (hgB a (n a))).2))
        _ = Λ ^ K := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
          exact Real.sqrt_sq (pow_nonneg hΛ K)
    refine le_trans (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hterm n) (abs_nonneg _)) ?_
    rw [← Finset.sum_mul]
    simp_rw [Finset.abs_prod]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ) (f := fun a j => |_root_.Formalism.FourierDecayAlt.F7.lagCo (grid a) j|)]
    calc (∏ a, ∑ j, |_root_.Formalism.FourierDecayAlt.F7.lagCo (grid a) j|) * Λ ^ K ≤ 1 * Λ ^ K :=
          mul_le_mul_of_nonneg_right (Finset.prod_le_one
            (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (fun a _ => sum_abs_lagCo_le_one_of_five_separated _ (fun i j hij =>
              hsep _ (hgY a i) _ (hgY a j) (fun h => hij (Prod.mk.inj (hginj a i a j h)).2))))
            (pow_nonneg hΛ K)
      _ = Λ ^ K := one_mul _
end
end GlobalTheory.GridsFromLayout
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.GridsFromLayout
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
open Finset
namespace GlobalTheory.GridsFromLayout
namespace _root_.GlobalTheory.GridsFromLayout
theorem _root_.solution : ∀ (P : _root_.Formalism.FourierDecayAlt.M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : _root_.Formalism.FourierDecayAlt.KB.Pl P Wp Wq) (nn : ℝ → ℝ) (Y : Finset ℝ) (Λ Λ₀ : ℝ) (K N : ℕ), (∀ y, 0 < nn y) → ((∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → 5 ≤ |y - y'|) ∧ N * (2 * P.r + 1) ≤ Y.card ∧ ∀ y ∈ Y, _root_.Formalism.FourierDecayAlt.I.OnCut P.u P.u' p.l0 y ∧ _root_.Formalism.FourierDecayAlt.I.OnCut P.u P.u' p.l0 (y + 1)) → (∀ y ∈ Y, nn y * nn (y + 1) ≤ Λ₀ ^ 2 * (_root_.Formalism.FourierDecayAlt.M.qC P (y : ℂ)).re) → 0 ≤ Λ → Λ₀ ^ 2 * (5 / 4 : ℝ) ^ N ≤ Λ ^ 2 → _root_.Formalism.FourierDecayAlt.P.TBBx5.WaveGrid p nn Y Λ K N ∧ _root_.Formalism.FourierDecayAlt.P.TBBx5.LiftGrid p nn Y Λ K N := by
  intro P Wp Wq _ _ _ _ _ _ p nn Y Λ Λ₀ K N hnn ⟨hsep, hcard, hcut⟩ hq hΛ hΛ₀
  refine ⟨?_, ?_⟩
  · unfold _root_.Formalism.FourierDecayAlt.P.TBBx5.WaveGrid
    intro j hj w hw hlen
    exact exists_grid_of_layout_lemma p nn Y Λ Λ₀ K N hnn hsep hcard hcut hq hΛ hΛ₀ _ (by omega) w hw hlen
  · unfold _root_.Formalism.FourierDecayAlt.P.TBBx5.LiftGrid
    intro b s hb hs hbs w hw hlen
    exact exists_grid_of_layout_lemma p nn Y Λ Λ₀ K N hnn hsep hcard hcut hq hΛ hΛ₀ _ (by omega) w hw hlen
end _root_.GlobalTheory.GridsFromLayout
end GlobalTheory.GridsFromLayout
