-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.typeNormMeas_of_typeComm_houseMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:31:50.913272+00:00
-- url     : https://prove2.me/submissions/e471189c-0c92-4e69-82ba-32b661b27e35

import Definitions.hex_0e.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasV
import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
import Theorems.hex_b6.hex_25.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_prW_inWb
import Theorems.hex_ba.hex_60.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_projection_hermitian_orthogonal
import Theorems.hex_50.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_prW_cont
import Theorems.hex_30.hex_44.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_cofR_cont
import Theorems.hex_7b.hex_81.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_gd_eq
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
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
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_92.hex_1c.Thm_Formalism_FourierDecayAlt_P_BigCellOpenDomain_gq_contDiffOn
import Theorems.hex_79.hex_86.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_ae_all_ne
import Theorems.hex_ac.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutBP_TNM_vDecomp
import Theorems.hex_50.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutBP_hsVec_norm_CinL
import Theorems.hex_39.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_m0_mulVec_invariant
import Theorems.hex_21.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_self_alt
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_G
import Theorems.hex_87.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_CinL_apply
import Theorems.hex_25.hex_b4.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_4d.hex_c6.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_mul
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_2f.hex_0e.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_mul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_e6.hex_7f.Thm_Formalism_FourierDecayAlt_P_PBJ_Dens_ptMatN_bigPt
import Theorems.hex_4b.hex_67.Thm_Formalism_FourierDecayAlt_P_PBM_hMat_one
import Theorems.hex_33.hex_69.Thm_Formalism_FourierDecayAlt_P_PBM_ptMatN_bigPt_head
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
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
import Theorems.hex_7e.hex_54.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_uw_mul
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_13.hex_82.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_base_parts
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_19.hex_e7.Thm_Formalism_FourierDecayAlt_P_jacquet_smooth_coordinates
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_82.hex_f3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_mul
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1
import Theorems.hex_7b.hex_73.Thm_P2M_PI_MirrorSection__uw_mul_58b4297bf430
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
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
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



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP.TNM
theorem _root_.solution (hTC : TypeComm) (hHM : HouseMeas) : TDM.TypeNormMeas := by
  intro Wp Wq _ _ _ _ _ _ P p Y A hThr hY ρ
  obtain ⟨hmU, hmW, -, -, -, hzeq, -⟩ := Formalism.FourierDecayAlt.P.Topx1.vecw_base_parts p.T.base p.hF
  obtain ⟨hν, hνz, hνν, -, -⟩ := id p.hF
  have he : inWb P.k P.r (p.m₀ *ᵥ p.ν') := hmW p.ν' hν
  have hee : herm (Hpk P.k P.r) (p.m₀ *ᵥ p.ν') (p.m₀ *ᵥ p.ν') = 1 := by
    rw [Formalism.FourierDecayAlt.P.Dx2.DF.herm_m0_mulVec_invariant p.m₀ hmU]; exact hνν
  have hez : herm (Hpk P.k P.r) (p.m₀ *ᵥ p.ν') p.T.base.z = 0 := by
    rw [hzeq, Formalism.FourierDecayAlt.P.Qx8.herm_smul_right', Formalism.FourierDecayAlt.P.Dx2.DF.herm_m0_mulVec_invariant p.m₀ hmU, hνz, mul_zero]
  have hzW : inWb P.k P.r p.T.base.z := (Formalism.FourierDecayAlt.P.Dx2.VV.std_vector_z p.T.base).1
  have hzz : herm (Hpk P.k P.r) p.T.base.z p.T.base.z ≠ 0 := by
    rw [Formalism.FourierDecayAlt.P.Dx2.DF.herm_self_alt]
    have := p.T.base.T_pos
    intro h
    have h2 := congrArg Complex.re h
    simp at h2; linarith
  have hzneg : (herm (Hpk P.k P.r) p.T.base.z p.T.base.z).re < 0 := by
    rw [Formalism.FourierDecayAlt.P.Dx2.DF.herm_self_alt]
    have := p.T.base.T_pos
    simp; linarith
  have he0 : p.m₀ *ᵥ p.ν' ≠ 0 := by
    intro h0; rw [h0] at hee; simp [herm] at hee
  obtain ⟨H, hHm, hHU, hHe⟩ := hHM P.k P.r p.T.base.z (p.m₀ *ᵥ p.ν') hzW hzneg he hez hee
  set TT : ℝ := Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z' with hTT
  set D0 : Set (Fin (P.r + 1) → ℂ) := {c | (∀ i, c i ≠ 0) ∧ TT < Complex.normSq (c (Fin.last P.r))} with hD0def
  set Φ : (Fin (P.r + 1) → ℂ) → ℝ := fun c =>
    ‖B.hsVec ((p.TP.E ρ).comp ((p.T.base.π (H (wq p c))).comp (B.JF p.T.base Y (gd p c))))‖ with hΦ

  have hGform : ∀ c : Fin (P.r + 1) → ℂ, TBB.Gp p (TBB.bigPt P.r c) =
      Complex.normSq (∏ a : Fin P.r, c a.castSucc) * (Complex.normSq (c (Fin.last P.r)) - TT) := by
    intro c
    show D.ptG TT P.r (Formalism.FourierDecayAlt.P.PBJ.bigPt c) = _
    unfold D.ptG
    rw [Formalism.FourierDecayAlt.P.PBM.ptMatN_bigPt_head, Formalism.FourierDecayAlt.P.PBJ.Dens.ptMatN_bigPt, Formalism.FourierDecayAlt.P.PBM.hMat_one,
      Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_castSucc, Complex.normSq_mul]
    ring

  have h1 : ∀ c ∈ D0, ‖B.hsVec ((p.TP.E ρ).comp (p.V Y (TBB.bigPt P.r c)))‖ = Φ c := by
    intro c hc
    obtain ⟨hd, hζ⟩ := hc
    have hG : 0 < TBB.Gp p (TBB.bigPt P.r c) := by
      rw [hGform]
      have h0 : (∏ a : Fin P.r, c a.castSucc) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hd _
      exact mul_pos (Complex.normSq_pos.2 h0) (by linarith)
    obtain ⟨hA, hhA, hB, hhB, l, hVeq, hAw, hl0⟩ := vDecomp p Y c hd hG
    set w := wq p c with hw
    have uA : IsUnit hA.det := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hhA.1
    have hwA : w = hA⁻¹ *ᵥ (l • (p.m₀ *ᵥ p.ν')) := by
      rw [← hAw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ uA, Matrix.one_mulVec]
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Matrix.mulVec_zero] at hAw
      exact (smul_ne_zero hl0 he0) hAw.symm
    have hwW : inWb P.k P.r w := prW_inWb (k := P.k) (r := P.r) hzW _
    have hwz : herm (Hpk P.k P.r) w p.T.base.z = 0 := projection_hermitian_orthogonal (k := P.k) (r := P.r) _ _ hzz
    obtain ⟨l', hl'⟩ := hHe w hwW hwz hw0
    have hHUw := hHU w
    set Mw := H w with hMw
    have uH : IsUnit Mw.det := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hHUw.1
    have hl'0 : l' ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hl'
      apply hw0
      rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul _ uH, ← Matrix.mulVec_mulVec, hl', Matrix.mulVec_zero]
    have hHinv : Mw⁻¹ *ᵥ (p.m₀ *ᵥ p.ν') = l'⁻¹ • w := by
      have h0 : Mw⁻¹ *ᵥ (Mw *ᵥ w) = w := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ uH, Matrix.one_mulVec]
      rw [hl', Matrix.mulVec_smul] at h0
      calc Mw⁻¹ *ᵥ (p.m₀ *ᵥ p.ν') = l'⁻¹ • (l' • Mw⁻¹ *ᵥ (p.m₀ *ᵥ p.ν')) := by
            rw [smul_smul, inv_mul_cancel₀ hl'0, one_smul]
        _ = l'⁻¹ • w := by rw [h0]
    set g := hA * Mw⁻¹ with hgdef
    have hg : g ∈ UWset P.k P.r p.T.base.z :=
      Formalism.FourierDecayAlt.P.LieBracketMultiplication.uw_mul hhA (Formalism.FourierDecayAlt.P.LieBracketMultiplication.uw_inv (hHU w))
    have hge : g *ᵥ (p.m₀ *ᵥ p.ν') = (l'⁻¹ * l) • (p.m₀ *ᵥ p.ν') := by
      rw [hgdef, ← Matrix.mulVec_mulVec, hHinv, Matrix.mulVec_smul, hAw, smul_smul]
    have hcomm := hTC P Wp p.T.base.π p.T.base.z (p.m₀ *ᵥ p.ν') p.TP p.T.base.π_rep p.T.base.π_cont
      p.T.base.π_unitary (by have := p.hl.2.2; omega) hzW p.T.base.T_pos he hez hee g hg (l'⁻¹ * l) hge ρ
    have hgH : g * Mw = hA := by
      rw [hgdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uH, Matrix.mul_one]
    have hπA : p.T.base.π hA = (p.T.base.π g).comp (p.T.base.π Mw) := by
      rw [← hgH]; exact p.T.base.π_rep.2 g hg Mw hHUw
    have key : (p.TP.E ρ).comp (p.V Y (TBB.bigPt P.r c)) = Formalism.FourierDecayAlt.P.Dx2.VV.CinL p.T.base g hB
        ((p.TP.E ρ).comp ((p.T.base.π Mw).comp (B.JF p.T.base Y (gd p c)))) := by
      rw [hVeq, Formalism.FourierDecayAlt.P.Dx2.VV.CinL_apply, Formalism.FourierDecayAlt.P.Dx2.VV.CinL_apply]
      unfold Formalism.FourierDecayAlt.P.Dx2.VV.Cin
      rw [hπA]
      ext v
      have := congrArg (fun L : Wp →L[ℂ] Wp => L ((p.T.base.π Mw) ((B.JF p.T.base Y (gd p c))
        ((p.T.base.π' hB⁻¹) v)))) hcomm
      simpa using this
    rw [key, CutBP.hsVec_norm_CinL p.T.base hg hhB]

  have h2 : ∀ c : Fin (P.r + 1) → ℂ, (∀ i, c i ≠ 0) → c ∉ D0 → p.V Y (TBB.bigPt P.r c) = 0 := by
    intro c hc hcD
    have hζ : Complex.normSq (c (Fin.last P.r)) ≤ TT := by
      by_contra h; exact hcD ⟨hc, lt_of_not_ge h⟩
    have hG : ¬ 0 < TBB.Gp p (TBB.bigPt P.r c) := by
      rw [hGform]
      exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (by linarith))
    show D.vecV p.T.base p.ν' p.m₀ Y (TBB.bigPt P.r c) = 0
    unfold D.vecV
    rw [dif_neg]
    exact fun h => hG h.2

  have hD0 : MeasurableSet D0 := by
    have ho1 : IsOpen {c : Fin (P.r + 1) → ℂ | ∀ i, c i ≠ 0} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
    have ho2 : IsOpen {c : Fin (P.r + 1) → ℂ | TT < Complex.normSq (c (Fin.last P.r))} :=
      isOpen_lt continuous_const (Complex.continuous_normSq.comp (continuous_apply _))
    have ho : IsOpen D0 := ho1.inter ho2
    exact ho.measurableSet
  have hqmap : Set.MapsTo (fun c : Fin (P.r + 1) → ℂ => ((fun i : Fin P.r => c i.castSucc), c (Fin.last P.r))) D0
      (JF.QDom P.k P.r p.T.base.z p.T.base.z') := fun c hc => ⟨fun a => hc.1 _, hc.2⟩
  have hqc : Continuous (fun c : Fin (P.r + 1) → ℂ => ((fun i : Fin P.r => c i.castSucc), c (Fin.last P.r))) :=
    (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply _)
  have hJ : ContinuousOn (fun c => B.JF p.T.base Y (gd p c)) D0 := by
    have h0 : ContDiffOn ℝ ((0 : ℕ) : WithTop ℕ∞) (fun q => B.JF p.T.base Y (B.gq p.T.base q))
        (JF.QDom P.k P.r p.T.base.z p.T.base.z') :=
      Formalism.FourierDecayAlt.P.jacquet_smooth_coordinates P.k P.r Wp Wq p.T.base A 0 Y hThr hY
    have h1' : ContinuousOn (fun q => B.JF p.T.base Y (B.gq p.T.base q))
        (JF.QDom P.k P.r p.T.base.z p.T.base.z') := h0.continuousOn
    have e : (fun c => B.JF p.T.base Y (gd p c)) = (fun q => B.JF p.T.base Y (B.gq p.T.base q)) ∘
        (fun c : Fin (P.r + 1) → ℂ => ((fun i : Fin P.r => c i.castSucc), c (Fin.last P.r))) := by
      funext c; rw [Function.comp_apply, gd_eq]
    rw [e]
    exact h1'.comp hqc.continuousOn hqmap
  have hgd : ContinuousOn (fun c => gd p c) D0 := by
    have h1' : ContinuousOn (fun q => B.gq p.T.base q) (JF.QDom P.k P.r p.T.base.z p.T.base.z') :=
      (Formalism.FourierDecayAlt.P.BigCellOpenDomain.gq_contDiffOn p.T.base 0).continuousOn
    have e : (fun c => gd p c) = (fun q => B.gq p.T.base q) ∘
        (fun c : Fin (P.r + 1) → ℂ => ((fun i : Fin P.r => c i.castSucc), c (Fin.last P.r))) := by
      funext c; rw [Function.comp_apply, gd_eq]
    rw [e]
    exact h1'.comp hqc.continuousOn hqmap
  have hwq : ContinuousOn (fun c => wq p c) D0 :=
    ((prW_cont (k := P.k) (r := P.r) p.T.base.z).comp (cofR_cont (k := P.k) (r := P.r) p.T.base)).comp_continuousOn hgd
  have hπH : Measurable (fun u => p.T.base.π (H u)) := by
    let U : Set (Fin (2 * P.r + P.k + 1) → Fin (2 * P.r + P.k + 1) → ℂ) := UWset P.k P.r p.T.base.z
    let f : (Fin (2 * P.r + P.k + 1) → Fin (2 * P.r + P.k + 1) → ℂ) → (Wp →L[ℂ] Wp) :=
      fun m => p.T.base.π (Matrix.of m)
    have hf : ContinuousOn f U := p.T.base.π_cont
    have hH' : Measurable (fun u => (Matrix.of.symm (H u) : Fin (2 * P.r + P.k + 1) → Fin (2 * P.r + P.k + 1) → ℂ)) :=
      hHm
    have hr : Continuous (U.restrict f) := hf.restrict
    exact hr.measurable.comp (hH'.subtype_mk (h := fun u => hHU u))
  have hA1 : AEStronglyMeasurable (fun c => p.T.base.π (H (wq p c))) (volume.restrict D0) :=
    (hπH.comp_aemeasurable (hwq.aemeasurable hD0)).aestronglyMeasurable
  have hA2 : AEStronglyMeasurable (fun c => B.JF p.T.base Y (gd p c)) (volume.restrict D0) :=
    hJ.aestronglyMeasurable hD0
  have hsc : Continuous (fun X : Wq →L[ℂ] Wp => B.hsVec X) := by
    unfold B.hsVec
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (ContinuousLinearMap.apply ℂ Wp (stdOrthonormalBasis ℂ Wq i)).continuous)
  have hGc : Continuous (fun x : (Wp →L[ℂ] Wp) × (Wq →L[ℂ] Wp) => ‖B.hsVec ((p.TP.E ρ).comp (x.1.comp x.2))‖) :=
    (hsc.comp (continuous_const.clm_comp (continuous_fst.clm_comp continuous_snd))).norm
  have h3 : AEStronglyMeasurable Φ (volume.restrict D0) := by
    have e : Φ = (fun x : (Wp →L[ℂ] Wp) × (Wq →L[ℂ] Wp) => ‖B.hsVec ((p.TP.E ρ).comp (x.1.comp x.2))‖) ∘
        (fun c => (p.T.base.π (H (wq p c)), B.JF p.T.base Y (gd p c))) := by
      rw [hΦ]; rfl
    rw [e]
    exact hGc.comp_aestronglyMeasurable (hA1.prodMk hA2)
  have hind : AEStronglyMeasurable (D0.indicator Φ) volume := (aestronglyMeasurable_indicator_iff hD0).2 h3
  refine hind.congr ?_
  filter_upwards [TDM.ae_all_ne P.r] with c hc
  by_cases hcD : c ∈ D0
  · rw [Set.indicator_of_mem hcD, h1 c hcD]
  · rw [Set.indicator_of_notMem hcD, h2 c hc hcD, ContinuousLinearMap.comp_zero]
    unfold B.hsVec
    simp only [ContinuousLinearMap.zero_apply]
    symm
    rw [norm_eq_zero]
    first
      | exact WithLp.toLp_zero 2 _
      | rfl
      | (ext i; simp)
end Formalism.FourierDecayAlt.P.CutBP.TNM
