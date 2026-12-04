-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LastBlockContinuity.rrBelow_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:21:27.34021+00:00
-- url     : https://prove2.me/submissions/20a3875d-5677-46e2-ad17-3959211f688b

import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_3d.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CcCoefMMono
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_a5.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectNonneg
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_23.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCutInside
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Theorems.hex_b3.hex_6e.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_formLev_tendsto
import Theorems.hex_55.hex_c6.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_isLocPt_app
import Theorems.hex_b9.hex_c3.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_heads_of_loc
import Theorems.hex_f5.hex_8f.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_ccCoefM_le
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
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_e9.hex_93.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_mono_c
import Theorems.hex_a7.hex_d1.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_nonneg
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_c9.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBL_rr_zero_of_not
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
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
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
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
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBE NumberField
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.LastBlockContinuity
theorem _root_.solution (P : M.Par) (p : KB.Pl P Wp Wq) (χ : ℝ → ℝ) (ε : ℝ) (hcf : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (i : ℕ) (hi : i ≤ P.r) (w : List C.Letter) (N : ℕ) (hw : w.length ≤ N) (h h' : C.LPt) (m : ℕ) (hm : 1 ≤ m)
    (hsz : D.ptSize h + m = i) (hsz' : D.ptSize h' + m = i)
    (hS : (∀ b ∈ h, 1 ≤ b.1 ∧ b.2 ≠ 0) → ∀ t0 : ℂ, t0 ≠ 0 → SlcOK p.T χ ε i hi w N P h m hsz hcf t0)
    (hS' : (∀ b ∈ h', 1 ≤ b.1 ∧ b.2 ≠ 0) → ∀ t0 : ℂ, t0 ≠ 0 → SlcOK p.T χ ε i hi w N P h' m hsz' hcf t0) :
    ContinuousOn (fun cc : ℂ × ℂ => p.RR (D.cutF p.T.base χ hcf ε) i w (h ++ [(m, cc.1)]) (h' ++ [(m, cc.2)]))
      (({0}ᶜ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ)) := by
  by_cases hh : (∀ b ∈ h, 1 ≤ b.1 ∧ b.2 ≠ 0) ∧ (∀ b ∈ h', 1 ≤ b.1 ∧ b.2 ≠ 0)
  · obtain ⟨hh1, hh2⟩ := hh
    set S : Set (ℂ × ℂ) := ({0}ᶜ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ) with hSdef
    have hlt : i < P.r + 1 := by omega
    have hform : ∀ cc ∈ S, p.RR (D.cutF p.T.base χ hcf ε) i w (h ++ [(m, cc.1)]) (h' ++ [(m, cc.2)]) =
        D.formLev p.T (M.sgn P p.l0) ⟨i, hlt⟩ w
          (fun a => xs p.T χ ε i hi w (h ++ [(m, cc.1)]) (hc_app h m hsz cc.1) hcf a)
          (fun a => xs p.T χ ε i hi w (h' ++ [(m, cc.2)]) (hc_app h' m hsz' cc.2) hcf a) := by
      intro cc hcc
      have l1 := isLocPt_app hh1 hm hcc.1 hsz
      have l2 := isLocPt_app hh2 hm hcc.2 hsz'
      unfold KB.Pl.RR D.RRplace
      rw [dif_pos ⟨l1, l2⟩, dif_pos hi]
      rfl
    rintro ⟨c0, c0'⟩ ⟨hc0, hc0'⟩
    obtain ⟨ε1, hε1, H1⟩ := hS hh1 c0 hc0
    obtain ⟨ε2, hε2, H2⟩ := hS' hh2 c0' hc0'
    choose δ1 Kb1 Dd1 hδ1 hDd1 hb1 using H1
    choose δ2 Kb2 Dd2 hδ2 hDd2 hb2 using H2
    set ε₀ : ℝ := min ε1 ε2 with hε₀
    have hε₀p : 0 < ε₀ := lt_min hε1 hε2
    set Bd : ℝ := ∑ a, (|Kb1 a| + |Kb2 a|) with hBd
    have hK1 : ∀ a, Kb1 a ≤ Bd := fun a => le_trans (le_abs_self _) (le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (Finset.single_le_sum (f := fun b => |Kb1 b| + |Kb2 b|) (fun b _ => by positivity) (Finset.mem_univ a)))
    have hK2 : ∀ a, Kb2 a ≤ Bd := fun a => le_trans (le_abs_self _) (le_trans (le_add_of_nonneg_left (abs_nonneg _))
      (Finset.single_le_sum (f := fun b => |Kb1 b| + |Kb2 b|) (fun b _ => by positivity) (Finset.mem_univ a)))
    set dn : ℂ × ℂ → ℝ := fun cc => ∑ a, (Dd1 a cc.1 + Dd2 a cc.2) with hdn
    have hdnT : Tendsto dn (𝓝[S] (c0, c0')) (𝓝 0) := by
      have h1 : Tendsto dn (𝓝 (c0, c0')) (𝓝 (∑ _a : Wd.Ix (Fin w.length), ((0 : ℝ) + 0))) :=
        tendsto_finsetSum _ fun a _ =>
          ((hDd1 a).comp (continuous_fst.tendsto (c0, c0'))).add ((hDd2 a).comp (continuous_snd.tendsto (c0, c0')))
      simp only [add_zero, Finset.sum_const_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hball : ∀ᶠ cc in 𝓝[S] (c0, c0'), ∀ a, dist cc.1 c0 < δ1 a ∧ dist cc.2 c0' < δ2 a := by
      refine nhdsWithin_le_nhds (Filter.eventually_all.2 fun a => ?_)
      exact ((continuous_fst.tendsto (c0, c0')).eventually (Metric.ball_mem_nhds c0 (hδ1 a))).and
        ((continuous_snd.tendsto (c0, c0')).eventually (Metric.ball_mem_nhds c0' (hδ2 a)))
    have hs1 : dist c0 c0 < 0 + 1 := by rw [dist_self]; norm_num
    have hx0 : ∀ a, JC.CCCoefM (p.T.bs (i : ℕ)) (P5.Auser P N + 1) (P5.mmUser P N) ε₀
          (xs p.T χ ε i hi w (h ++ [(m, c0)]) (hc_app h m hsz c0) hcf a) ∧
        B.CCle (P5.Auser P N + 1) (P5.mmUser P N) (xs p.T χ ε i hi w (h ++ [(m, c0)]) (hc_app h m hsz c0) hcf a) Bd := by
      intro a
      obtain ⟨-, q1, q2, -, -⟩ := hb1 a c0 (by rw [dist_self]; exact hδ1 a)
      exact ⟨ccCoefM_le q1 (min_le_left _ _), Formalism.FourierDecayAlt.P.JCx2.pd_ccle_mono_c q2 (hK1 a)⟩
    have hy0 : ∀ a, JC.CCCoefM (p.T.bs (i : ℕ)) (P5.Auser P N + 1) (P5.mmUser P N) ε₀
          (xs p.T χ ε i hi w (h' ++ [(m, c0')]) (hc_app h' m hsz' c0') hcf a) ∧
        B.CCle (P5.Auser P N + 1) (P5.mmUser P N) (xs p.T χ ε i hi w (h' ++ [(m, c0')]) (hc_app h' m hsz' c0') hcf a) Bd := by
      intro a
      obtain ⟨-, q1, q2, -, -⟩ := hb2 a c0' (by rw [dist_self]; exact hδ2 a)
      exact ⟨ccCoefM_le q1 (min_le_right _ _), Formalism.FourierDecayAlt.P.JCx2.pd_ccle_mono_c q2 (hK2 a)⟩
    have hT := formLev_tendsto P p.T (M.sgn P p.l0) ⟨i, hlt⟩ w N hw ε₀ hε₀p (𝓝[S] (c0, c0'))
      (fun a => xs p.T χ ε i hi w (h ++ [(m, c0)]) (hc_app h m hsz c0) hcf a)
      (fun a => xs p.T χ ε i hi w (h' ++ [(m, c0')]) (hc_app h' m hsz' c0') hcf a)
      (fun cc a => xs p.T χ ε i hi w (h ++ [(m, cc.1)]) (hc_app h m hsz cc.1) hcf a)
      (fun cc a => xs p.T χ ε i hi w (h' ++ [(m, cc.2)]) (hc_app h' m hsz' cc.2) hcf a) Bd dn hdnT hx0 hy0 ?_
    · have hcc0 : ((c0, c0') : ℂ × ℂ) ∈ S := ⟨hc0, hc0'⟩
      have e0 : p.RR (D.cutF p.T.base χ hcf ε) i w (h ++ [(m, c0)]) (h' ++ [(m, c0')]) =
          D.formLev p.T (M.sgn P p.l0) ⟨i, hlt⟩ w
            (fun a => xs p.T χ ε i hi w (h ++ [(m, c0)]) (hc_app h m hsz c0) hcf a)
            (fun a => xs p.T χ ε i hi w (h' ++ [(m, c0')]) (hc_app h' m hsz' c0') hcf a) := hform (c0, c0') hcc0
      show Tendsto _ (𝓝[S] (c0, c0')) (𝓝 (p.RR (D.cutF p.T.base χ hcf ε) i w (h ++ [(m, c0)]) (h' ++ [(m, c0')])))
      rw [e0]
      refine hT.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with cc hcc
      exact (hform cc hcc).symm
    · filter_upwards [hball] with cc hcc
      have hn1 : ∀ b, 0 ≤ Dd1 b cc.1 := fun b =>
        Formalism.FourierDecayAlt.P.JCx2.pd_ccle_nonneg (hb1 b cc.1 (hcc b).1).2.2.2.2
      have hn2 : ∀ b, 0 ≤ Dd2 b cc.2 := fun b =>
        Formalism.FourierDecayAlt.P.JCx2.pd_ccle_nonneg (hb2 b cc.2 (hcc b).2).2.2.2.2
      have hle1 : ∀ a, Dd1 a cc.1 ≤ dn cc := fun a =>
        le_trans (le_add_of_nonneg_right (hn2 a))
          (Finset.single_le_sum (f := fun b => Dd1 b cc.1 + Dd2 b cc.2) (fun b _ => add_nonneg (hn1 b) (hn2 b))
            (Finset.mem_univ a))
      have hle2 : ∀ a, Dd2 a cc.2 ≤ dn cc := fun a =>
        le_trans (le_add_of_nonneg_left (hn1 a))
          (Finset.single_le_sum (f := fun b => Dd1 b cc.1 + Dd2 b cc.2) (fun b _ => add_nonneg (hn1 b) (hn2 b))
            (Finset.mem_univ a))
      refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
      · obtain ⟨-, q1, q2, -, -⟩ := hb2 a cc.2 (hcc a).2
        exact ⟨ccCoefM_le q1 (min_le_right _ _), Formalism.FourierDecayAlt.P.JCx2.pd_ccle_mono_c q2 (hK2 a)⟩
      · obtain ⟨-, -, -, q3, q4⟩ := hb1 a cc.1 (hcc a).1
        exact ⟨ccCoefM_le q3 (min_le_left _ _), Formalism.FourierDecayAlt.P.JCx2.pd_ccle_mono_c q4 (hle1 a)⟩
      · obtain ⟨-, -, -, q3, q4⟩ := hb2 a cc.2 (hcc a).2
        exact ⟨ccCoefM_le q3 (min_le_right _ _), Formalism.FourierDecayAlt.P.JCx2.pd_ccle_mono_c q4 (hle2 a)⟩
  · refine (continuousOn_const (c := (0 : ℂ))).congr fun cc _ => ?_
    exact PBL.rr_zero_of_not p _ _ w _ _ (fun hl => hh ⟨heads_of_loc hl.1, heads_of_loc hl.2⟩)
end Formalism.FourierDecayAlt.P.LastBlockContinuity
