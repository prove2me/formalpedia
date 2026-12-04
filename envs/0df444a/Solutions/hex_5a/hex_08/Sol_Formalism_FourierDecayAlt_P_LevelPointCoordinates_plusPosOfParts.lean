-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.plusPosOfParts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:32.837707+00:00
-- url     : https://prove2.me/submissions/bd44f7f8-4e14-4750-9e20-9c89bf875416

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_b2.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHead
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Definitions.hex_4d.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EventuallyLevelPointMemOpen
import Theorems.hex_b0.hex_aa.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_EB_gl
import Theorems.hex_f5.hex_93.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_map_AAx
import Theorems.hex_a1.hex_6f.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_dz_const_smul
import Theorems.hex_29.hex_3c.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_eventually_level_point_mem_open
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_53.hex_52.Thm_Formalism_FourierDecayAlt_P5_Rad_glev0
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_97.hex_06.Thm_Formalism_FourierDecayAlt_P_CapelliUnderIntegral_glev0
import Theorems.hex_39.hex_ed.Thm_Formalism_FourierDecayAlt_P_CellSmoothness_glev0
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_c6.hex_32.Thm_Formalism_FourierDecayAlt_P_HeadLetterLemmas_nL_glev0
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_5d.hex_53.Thm_Formalism_FourierDecayAlt_P_JFxB_glev0
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_3b.hex_f2.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_upper_minor_of_level_point
import Theorems.hex_07.hex_d2.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_x0_GV
import Theorems.hex_d6.hex_9d.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_apply
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_04.hex_64.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_glev0
import Theorems.hex_66.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBG_La_AAx
import Theorems.hex_af.hex_99.Thm_Formalism_FourierDecayAlt_P_PBG_La_rule
import Theorems.hex_aa.hex_04.Thm_Formalism_FourierDecayAlt_P_PBG_letter_plus_component_one
import Theorems.hex_a0.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBG_letter_plus_component_zero
import Theorems.hex_23.hex_ad.Thm_Formalism_FourierDecayAlt_P_PBG_position_level_zero_coord
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_87.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mul
import Theorems.hex_55.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx4_glev0
import Theorems.hex_6c.hex_8a.Thm_Formalism_FourierDecayAlt_P_Qx4_glev_mul
import Theorems.hex_db.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_E
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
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
import Theorems.hex_2c.hex_91.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_glev0
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_a8.hex_b5.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_glev0
import Theorems.hex_2c.hex_86.Thm_Formalism_FourierDecayAlt_P_WordKeyIdentity_glev0
import Theorems.hex_bf.hex_8b.Thm_Formalism_FourierDecayAlt_P_adjoin_lower_unipotent
import Theorems.hex_7a.hex_34.Thm_Formalism_FourierDecayAlt_P_head_algebra_relations
import Theorems.hex_fa.hex_28.Thm_Formalism_FourierDecayAlt_P_rule_of_eq
import Theorems.hex_e8.hex_7e.Thm_Formalism_FourierDecayAlt_Q_EabLie_glev_mul
import Theorems.hex_2e.hex_b8.Thm_Formalism_FourierDecayAlt_Q_TPresLie_glev_mul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_b0.hex_ea.Thm_P2M_Formalism_FourierDecayAlt_P_PBG_AAop_congr__23af70070c46
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_52.hex_4e.Thm_QmCapCommW_glev_mul
import Theorems.hex_d4.hex_d7.Thm_QnRdSkewW_glev_mul
import Theorems.hex_30.hex_7f.Thm_QnYLeibnizW_glev_mul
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
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5
variable {k r j : ℕ}
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem _root_.solution : CutHL.PlusPosOfParts := by
  intro hNf hDmn hL hT hFr k r j hj z z' E _ _ Dm Φ Z γ τ hj1 hH Y
  obtain ⟨hz, hz', hD, hDs, ⟨hS, hRe, hLe⟩, hZ, hτ, hγ, hx⟩ := hH
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  set x₁ := x0 k r (m + 1) hj Z τ γ with hx₁
  have hxG : x₁ ∈ Q.Glev k r 0 := SingleEntryHermitianProducts.glev0 (x0_GV hj hZ hτ hγ)
  have hxGD : x₁ ∈ Q.Glev k r 0 ∩ Dm := ⟨hxG, hx⟩
  set u : ℂ := (Y : ℂ) + ((2 * r + k : ℕ) : ℂ) / 2 with hu

  have hR : ∀ g ∈ Q.Glev k r 0 ∩ Dm, ∀ p q, C3.InNp k r p q → Q.EH k r p q Φ g = C3.dpsiP k r z' p q • Φ g :=
    fun g hg p q hpq => Formalism.FourierDecayAlt.P.rule_of_eq E k r z' Φ g hz' (fun n hn => (hRe g hg n hn).2) p q hpq

  set v₀ := PBG.vK hD Φ hS with hv₀
  let La' : SB E hD →ₗ[ℂ] E := (PBG.La hD Φ hS x₁).comp (SB E hD).val.toLinearMap
  have hLa' : ∀ x : SB E hD, La' x = (((x : Module.End ℂ (VS k r 0 Dm E)) v₀ : VS k r 0 Dm E) : Q.Mx k r → E) x₁ :=
    fun x => rfl
  have hRR : C3.RightRuleFn k r z' (EB hD) La' := by
    intro x p q hpq
    exact PBG.La_rule hD z' Φ hS hR x₁ x.1 p q hpq

  have hAA : ∀ (n : ℕ) (hn : n ≤ r), La' (C3.AAx k r (EB hD) (PBG.xi0 x₁) n hn u) = C3.AAop k r n hn u Φ x₁ := by
    intro n hn
    show PBG.La hD Φ hS x₁ ((SB E hD).val (C3.AAx k r (EB hD) (PBG.xi0 x₁) n hn u)) = _
    rw [map_AAx]
    exact PBG.La_AAx hD Φ hS x₁ hxGD n hn u

  have hvK : ∀ g ∈ Q.Glev k r 0 ∩ Dm, ∀ a : Fin (m + 1) → ℂ, (v₀ : Q.Mx k r → E) (nL k r (m + 1) hj a * g) =
      psi k r z cStd (nL k r (m + 1) hj a) • (v₀ : Q.Mx k r → E) g := by
    intro g hg a
    have hng : nL k r (m + 1) hj a * g ∈ Q.Glev k r 0 ∩ Dm :=
      ⟨Formalism.FourierDecayAlt.P.Qx3.glev_mul (HeadLetterLemmas.nL_glev0 hj a) hg.1, (hLe g hg a).1⟩
    show cut k r 0 Dm Φ _ = _ • cut k r 0 Dm Φ g
    rw [cut_of_mem Φ hng, cut_of_mem Φ hg, (hLe g hg a).2]
  have hxEq : ∀ x : SB E hD, ∀ a : Fin (m + 1) → ℂ,
      (((x : Module.End ℂ (VS k r 0 Dm E)) v₀ : VS k r 0 Dm E) : Q.Mx k r → E) (nL k r (m + 1) hj a * x₁) =
        psi k r z cStd (nL k r (m + 1) hj a) • (((x : Module.End ℂ (VS k r 0 Dm E)) v₀ : VS k r 0 Dm E) : Q.Mx k r → E) x₁ :=
    fun x a => Formalism.FourierDecayAlt.P.adjoin_lower_unipotent E k r (m + 1) hj z Dm hD (fun g hg a => (hLe g hg a).1) x.1 x.2 v₀ hvK
      x₁ hxGD a

  have hLL : ∀ (b : Fin (m + 1)) (x : SB E hD),
      La' (EB hD (eI k r ⟨m + 1, by omega⟩) (eI k r ⟨b, by omega⟩) * x) = (τ * Z⁻¹ b (Fin.last m)) • La' x := by
    intro b x
    rw [hLa', hLa']
    show ((PBG.E0 hD _ _ ((x : Module.End ℂ (VS k r 0 Dm E)) v₀) : VS k r 0 Dm E) : Q.Mx k r → E) x₁ = _
    rw [PBG.E0, ev_E hD _ _ _ hxGD, PBG.position_level_zero_coord, PBG.position_level_zero_coord]
    have h := hL E k r (m + 1) hj z Dm _ Z τ γ hj1 hz hD ((x : Module.End ℂ (VS k r 0 Dm E)) v₀).2.1 hZ hτ hγ hx
      (hxEq x) b
    rw [h]
    rfl

  have hxi : ∀ (a : Fin (m + 1)) (q : Fin (2 * r + k + 1)),
      PBG.xi0 x₁ ⟨a, by omega⟩ q = if h : q.val < m + 1 then Z a ⟨q, h⟩ else 0 := by
    intro a q
    rw [hx₁, upper_minor_of_level_point hj Z τ γ ⟨a, by omega⟩ q (by show a.val < m + 1 + 1; omega)]
    by_cases hq : q.val < m + 1
    · rw [dif_pos (by omega), dif_pos hq, zfull_apply, dif_pos ⟨a.isLt, hq⟩]
    · rw [dif_neg hq]
      split_ifs with h1
      · rw [zfull_apply, dif_neg (by simp; omega), if_neg (by simp; omega)]
      · rfl
  have hxl : ∀ q : Fin (2 * r + k + 1), PBG.xi0 x₁ ⟨m + 1, by omega⟩ q = if q.val = m + 1 then τ else 0 := by
    intro q
    rw [hx₁, upper_minor_of_level_point hj Z τ γ ⟨m + 1, by omega⟩ q (by simp)]
    by_cases hq : q.val = m + 1
    · rw [dif_pos (by omega), if_pos hq, zfull_apply, dif_neg (by simp), if_pos ⟨rfl, hq⟩]
    · rw [if_neg hq]
      split_ifs with h1
      · rw [zfull_apply, dif_neg (by simp), if_neg (by simp; omega)]
      · rfl

  have hHA := Formalism.FourierDecayAlt.P.head_algebra_relations (SB E hD) E k r m (by omega) z' (EB hD) La' (PBG.xi0 x₁) Z τ u
    (EB_gl hD) hRR hZ hτ hLL hxi hxl

  set y := C3.AAx k r (EB (E := E) hD) (PBG.xi0 x₁) (m + 1) (by omega) u with hy
  have hcomm := (hFr (SB E hD) k r (m + 1) hj (EB (E := E) hD) Z τ τ u γ (EB_gl hD) hZ hτ hτ hγ).2
  have hyE : y * EB (E := E) hD (eI k r ⟨m + 1, by omega⟩) (eI k r ⟨m + 1, by omega⟩) =
      EB (E := E) hD (eI k r ⟨m + 1, by omega⟩) (eI k r ⟨m + 1, by omega⟩) * y := hcomm.symm
  have hT1 : La' (EB (E := E) hD (eI k r ⟨m + 1, by omega⟩) (eI k r ⟨m + 1, by omega⟩) * y) =
      τ • PBP.dz (fun τ' => (((y : Module.End ℂ (VS k r 0 Dm E)) v₀ : VS k r 0 Dm E) : Q.Mx k r → E)
        (x0 k r (m + 1) hj Z τ' γ)) τ := by
    rw [hLa']
    show ((PBG.E0 hD _ _ ((y : Module.End ℂ (VS k r 0 Dm E)) v₀) : VS k r 0 Dm E) : Q.Mx k r → E) x₁ = _
    rw [PBG.E0, ev_E hD _ _ _ hxGD, PBG.position_level_zero_coord]
    exact hT E k r (m + 1) hj Dm _ Z τ γ hD ((y : Module.End ℂ (VS k r 0 Dm E)) v₀).2.1 hZ hτ hγ hx
  have hev : (fun τ' => (((y : Module.End ℂ (VS k r 0 Dm E)) v₀ : VS k r 0 Dm E) : Q.Mx k r → E)
        (x0 k r (m + 1) hj Z τ' γ)) =ᶠ[𝓝 τ]
      fun τ' => C3.AAop k r (m + 1) (by omega) u Φ (x0 k r (m + 1) hj Z τ' γ) := by
    filter_upwards [eventually_level_point_mem_open hj hZ hτ γ hD hx] with τ' ⟨hτ', hx'⟩
    have hxGD' : x0 k r (m + 1) hj Z τ' γ ∈ Q.Glev k r 0 ∩ Dm := ⟨SingleEntryHermitianProducts.glev0 (x0_GV hj hZ hτ' hγ), hx'⟩
    have hy' : y = C3.AAx k r (EB (E := E) hD) (PBG.xi0 (x0 k r (m + 1) hj Z τ' γ)) (m + 1) (by omega) u :=
      ((hFr (SB E hD) k r (m + 1) hj (EB (E := E) hD) Z τ τ' u γ (EB_gl hD) hZ hτ hτ' hγ).1).symm
    have h1 : (((y : Module.End ℂ (VS k r 0 Dm E)) v₀ : VS k r 0 Dm E) : Q.Mx k r → E) (x0 k r (m + 1) hj Z τ' γ) =
        C3.AAop k r (m + 1) (by omega) u Φ (x0 k r (m + 1) hj Z τ' γ) := by
      rw [hy']
      show PBG.La hD Φ hS _ ((SB E hD).val (C3.AAx k r (EB (E := E) hD) _ (m + 1) _ u)) = _
      rw [map_AAx]
      exact PBG.La_AAx hD Φ hS _ hxGD' (m + 1) _ u
    exact h1
  have hdz : PBP.dz (fun τ' => (((y : Module.End ℂ (VS k r 0 Dm E)) v₀ : VS k r 0 Dm E) : Q.Mx k r → E)
      (x0 k r (m + 1) hj Z τ' γ)) τ =
      PBP.dz (fun τ' => C3.AAop k r (m + 1) (by omega) u Φ (x0 k r (m + 1) hj Z τ' γ)) τ := by
    unfold PBP.dz; rw [hev.fderiv_eq]
  have hvj : (fun τ' => D.vLet k r z z' (m + 1) (by omega) (true, Y) 0 Φ (x0 k r (m + 1) hj Z τ' γ)) =ᶠ[𝓝 τ]
      fun τ' => (Z.det)⁻¹ • C3.AAop k r (m + 1) (by omega) u Φ (x0 k r (m + 1) hj Z τ' γ) := by
    filter_upwards [eventually_level_point_mem_open hj hZ hτ γ hD hx] with τ' ⟨hτ', _⟩
    rw [PBG.letter_plus_component_zero, (hDmn k r (m + 1) hj z z' Z τ' γ hZ hτ' hγ).1]
  have hdzv : PBP.dz (fun τ' => D.vLet k r z z' (m + 1) (by omega) (true, Y) 0 Φ (x0 k r (m + 1) hj Z τ' γ)) τ =
      (Z.det)⁻¹ • PBP.dz (fun τ' => C3.AAop k r (m + 1) (by omega) u Φ (x0 k r (m + 1) hj Z τ' γ)) τ := by
    have := dz_const_smul (fun τ' => C3.AAop k r (m + 1) (by omega) u Φ (x0 k r (m + 1) hj Z τ' γ)) (Z.det)⁻¹
      (inv_ne_zero hZ) τ
    unfold PBP.dz at this ⊢
    rw [hvj.fderiv_eq]
    exact this
  have hv2 : D.vLet k r z z' (m + 1 + 1) hj (true, Y) 0 Φ x₁ = (Z.det * τ)⁻¹ • C3.AAop k r (m + 1 + 1) hj u Φ x₁ := by
    rw [PBG.letter_plus_component_zero, (hDmn k r (m + 1) hj z z' Z τ γ hZ hτ hγ).2]
  have hv1 : D.vLet k r z z' (m + 1) (by omega) (true, Y) 0 Φ x₁ = (Z.det)⁻¹ • C3.AAop k r (m + 1) (by omega) u Φ x₁ := by
    rw [PBG.letter_plus_component_zero, (hDmn k r (m + 1) hj z z' Z τ γ hZ hτ hγ).1]
  have hv0 : D.vLet k r z z' (m + 1) (by omega) (true, Y) 1 Φ x₁ = (Z.det)⁻¹ • C3.AAop k r m (by omega) u Φ x₁ := by
    rw [PBG.letter_plus_component_one z z' (m + 1) (by omega) (by omega) Y Φ x₁, (hDmn k r (m + 1) hj z z' Z τ γ hZ hτ hγ).1,
      PBG.AAop_congr' (show m + 1 - 1 = m by omega)]
  have hmid : La' (y * (algebraMap ℂ (SB E hD) (u - ((m + 1 : ℕ) : ℂ)) +
      EB (E := E) hD (eI k r ⟨m + 1, by omega⟩) (eI k r ⟨m + 1, by omega⟩))) =
      (u - ((m + 1 : ℕ) : ℂ)) • C3.AAop k r (m + 1) (by omega) u Φ x₁ +
        τ • PBP.dz (fun τ' => C3.AAop k r (m + 1) (by omega) u Φ (x0 k r (m + 1) hj Z τ' γ)) τ := by
    rw [mul_add, map_add, ← Algebra.commutes, ← Algebra.smul_def, map_smul, hyE, hT1, hdz, hy, hAA]
  rw [hmid, hAA, hAA] at hHA
  have hk : u - ((m + 1 : ℕ) : ℂ) = (Y : ℂ) + levelZeroKernel k r (m + 1) := by
    simp only [hu, levelZeroKernel]
    push_cast [Nat.cast_sub (show m + 1 ≤ r by omega)]
    ring
  show D.vLet k r z z' (m + 1 + 1) hj (true, Y) 0 Φ x₁ =
    ((Y : ℂ) + levelZeroKernel k r (m + 1)) • D.vLet k r z z' (m + 1) (by omega) (true, Y) 0 Φ x₁ +
      τ • PBP.dz (fun τ' => D.vLet k r z z' (m + 1) (by omega) (true, Y) 0 Φ (x0 k r (m + 1) hj Z τ' γ)) τ -
      τ • D.vLet k r z z' (m + 1) (by omega) (true, Y) 1 Φ x₁
  rw [hv2, hv1, hdzv, hv0]
  have hHA' : (Z.det * τ)⁻¹ • C3.AAop k r (m + 1 + 1) hj u Φ x₁ =
      (Z.det)⁻¹ • ((u - ((m + 1 : ℕ) : ℂ)) • C3.AAop k r (m + 1) (by omega) u Φ x₁ +
        τ • PBP.dz (fun τ' => C3.AAop k r (m + 1) (by omega) u Φ (x0 k r (m + 1) hj Z τ' γ)) τ) -
      (τ * (Z.det)⁻¹) • C3.AAop k r m (by omega) u Φ x₁ := hHA
  rw [hHA', hk]
  module
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
