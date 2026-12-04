-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSSAdjPt_of_radAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:33:00.09848+00:00
-- url     : https://prove2.me/submissions/0d79ec09-c988-466a-9a6d-2895909ca743

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
import Theorems.hex_0a.hex_51.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdj_shift_block_lower_component
import Theorems.hex_15.hex_72.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdj_shift_block_upper_component
import Theorems.hex_f1.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdj_blk_zero
import Theorems.hex_1f.hex_5a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdj_blk_zero_star
import Theorems.hex_4e.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdj_pj_pt
import Theorems.hex_20.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdj_xEx_ne
import Theorems.hex_c3.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdj_xEx_star
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_38.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_exists_proj
import Theorems.hex_84.hex_31.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_hs_pair
import Theorems.hex_90.hex_73.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_pt_of_tests
import Theorems.hex_b9.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_rawR_smul
import Theorems.hex_65.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_rawR_zero
import Theorems.hex_ca.hex_95.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_sec_expand
import Theorems.hex_dc.hex_a0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_ss_pt
import Theorems.hex_ea.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ann_open
import Theorems.hex_1a.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_rawR_smul
import Theorems.hex_93.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_rawR_zero
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_03.hex_d3.Thm_Formalism_FourierDecayAlt_P_NFx2_blk_zero
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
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
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_c7.hex_6a.Thm_PI_UnitaryGroupMassFormula_DLm_HBx_blk_zero
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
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
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub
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



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdj Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdjH Formalism.FourierDecayAlt.P.NFx4
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTRadAdj → GTSSAdjPt := by
  intro hRA Wp Wq _ _ _ _ _ _ P Bs X d hH e he hk s t hst hL l hl ρ ρ' ζ0 hζ0
  have hpl := hH.1
  have hk2 := hH.2.1
  have hRel := hH.2.2.2.2.2.1
  have hQQ := hH.2.2.2.2.2.2
  let c0 : Fin P.r → ℂ := fun _ => 1
  have hc0 : c0 ∈ OmX P.r := fun _ => one_ne_zero
  let qOf : ∀ ζ : ℂ, ζ ∈ Ann P → MA.Qp P.r P.TT := fun ζ hζ => ⟨(c0, ζ), ⟨fun _ => one_ne_zero, hζ⟩⟩
  by_cases hU : M.Up P l ρ ρ'
  ·
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ann_open P) ζ0 hζ0
    set r : ℝ := ε / 3 with hrdef
    have hr : 0 < r := by rw [hrdef]; linarith
    have hK : Metric.closedBall ζ0 (2 * r) ⊆ Ann P :=
      (Metric.closedBall_subset_ball (by rw [hrdef]; linarith)).trans hball
    have hBr : Metric.ball ζ0 r ⊆ Ann P := (Metric.ball_subset_ball (by rw [hrdef]; linarith)).trans hball
    set Yr : ℝ := 1 + ∑ i ∈ Finset.Icc 1 (P.k - 1), |M.rho P ρ i| with hYr
    set x : ℂ := M.xEx P {l} ρ (Yr : ℂ) with hxdef
    have hx : x ≠ 0 := xEx_ne P l ρ
    have hxs : star x = x := xEx_star P l ρ Yr
    have hYs : star (Yr : ℂ) = (Yr : ℂ) := Complex.conj_ofReal Yr
    let χ : ContDiffBump ζ0 := ⟨r, 2 * r, hr, by linarith⟩
    set g : ℂ → ℂ := fun ζ => ((χ ζ : ℝ) : ℂ) with hgdef
    have hgc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := Complex.ofRealCLM.contDiff.comp χ.contDiff
    have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Ann P) := hgc.contDiffOn
    have hg1 : ∀ ζ ∈ Metric.closedBall ζ0 r, g ζ = 1 := by
      intro ζ hζ
      simp only [hgdef, χ.one_of_mem_closedBall hζ, Complex.ofReal_one]
    have hg0 : ∀ ζ, ζ ∉ Metric.closedBall ζ0 (2 * r) → g ζ = 0 := by
      intro ζ hζ
      have h0 : χ ζ = 0 := by
        by_contra h
        have hs : ζ ∈ Function.support χ := h
        rw [χ.support_eq] at hs
        exact hζ (Metric.ball_subset_closedBall hs)
      simp only [hgdef, h0, Complex.ofReal_zero]
    obtain ⟨Ψ, hΨr, hΨp⟩ := exists_proj P Bs hpl hk2 e he d hk g hg ρ'
    set H : ℂ → ℂ := fun ζ => x * (star (s l ρ' ρ ζ) - t l ρ ρ' ζ) with hHdef
    have hsc : ContinuousOn (s l ρ' ρ) (Ann P) := (hst l ρ' ρ).1.continuousOn
    have htc : ContinuousOn (t l ρ ρ') (Ann P) := (hst l ρ ρ').2.continuousOn
    have hHc : ContinuousOn H (Ann P) :=
      continuousOn_const.mul ((continuous_star.comp_continuousOn hsc).sub htc)
    suffices hH0 : H ζ0 = 0 by
      have h1 : star (s l ρ' ρ ζ0) - t l ρ ρ' ζ0 = 0 := (mul_eq_zero.1 hH0).resolve_left hx
      exact (sub_eq_zero.1 h1).symm
    refine pt_of_tests Metric.isOpen_ball (hHc.mono hBr) (fun φ hφ hφc hφs => ?_) ζ0 (Metric.mem_ball_self hr)
    set f : ℂ → ℂ := fun ζ => ((φ ζ : ℝ) : ℂ) with hfdef
    have hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Ann P) :=
      (Complex.ofRealCLM.contDiff.comp hφ).contDiffOn
    have hφ0 : ∀ ζ, ζ ∉ Metric.ball ζ0 r → φ ζ = 0 := fun ζ hζ =>
      image_eq_zero_of_notMem_tsupport (fun h => hζ (hφs h))
    have hfg : ∀ ζ, ((φ ζ : ℝ) : ℂ) * g ζ = ((φ ζ : ℝ) : ℂ) := by
      intro ζ
      by_cases hζ : ζ ∈ Metric.closedBall ζ0 r
      · rw [hg1 ζ hζ, mul_one]
      · rw [hφ0 ζ (fun h => hζ (Metric.ball_subset_closedBall h))]
        simp
    obtain ⟨Φ, hΦr, hΦp⟩ := exists_proj P Bs hpl hk2 e he d hk f hf ρ

    have hT1 : ∀ q : MA.Qp P.r P.TT, rawR P Bs.μsec e ((X.t (Yr : ℂ) 1 0 Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
        Q.Fn P.k P.r (Wq →L[ℂ] Wp)) ρ' q = x * (s l ρ' ρ q.1.2 * f q.1.2) := by
      intro q
      have hb := shift_block_lower_component hRel hQQ hl hU (Yr : ℂ) Φ
      rw [hΦp] at hb
      have h1 := pj_pt P Bs hpl hk2 e he d hk ρ' (X.t (Yr : ℂ) 1 0 Φ) ρ' q
      rw [if_pos rfl, one_mul] at h1
      rw [← h1, hb, Submodule.coe_smul, rawR_smul, pj_pt P Bs hpl hk2 e he d hk, if_pos rfl, one_mul,
        (ss_pt P Bs hpl hk2 e he d s t hst hL hl Φ ρ' q).1]
      congr 1
      rw [Finset.sum_eq_single ρ (fun σ _ hσ => by rw [hΦr, if_neg hσ, zero_mul, mul_zero]) (by simp), hΦr,
        if_pos rfl, one_mul]
    have hT2 : ∀ q : MA.Qp P.r P.TT, rawR P Bs.μsec e ((X.t (Yr : ℂ) 0 1 Ψ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
        Q.Fn P.k P.r (Wq →L[ℂ] Wp)) ρ q = x * (t l ρ ρ' q.1.2 * g q.1.2) := by
      intro q
      have hb := shift_block_upper_component hRel hQQ hl hU (Yr : ℂ) Ψ
      rw [hΨp] at hb
      have h1 := pj_pt P Bs hpl hk2 e he d hk ρ (X.t (Yr : ℂ) 0 1 Ψ) ρ q
      rw [if_pos rfl, one_mul] at h1
      rw [← h1, hb, Submodule.coe_smul, rawR_smul, pj_pt P Bs hpl hk2 e he d hk, if_pos rfl, one_mul,
        (ss_pt P Bs hpl hk2 e he d s t hst hL hl Ψ ρ q).2]
      congr 1
      rw [Finset.sum_eq_single ρ' (fun σ _ hσ => by rw [hΨr, if_neg hσ, zero_mul, mul_zero]) (by simp), hΨr,
        if_pos rfl, one_mul]

    have hvan : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Ann P ∧ ∀ ζ ∈ Ann P, ζ ∉ K →
        (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ) = 0 ∧
          (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ) = 0 := by
      refine ⟨Metric.closedBall ζ0 (2 * r), isCompact_closedBall _ _, hK, fun ζ hζ hnK => ⟨?_, ?_⟩⟩
      · have hfz : f ζ = 0 := by
          rw [hfdef]
          simp only
          rw [hφ0 ζ (fun h => hnK ((Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall h))]
          simp
        refine (sec_expand P Bs hpl hk2 e he Φ (qOf ζ hζ)).trans (Finset.sum_eq_zero fun σ _ => ?_)
        rw [hΦr]
        show (_ * ((if σ = ρ then 1 else 0) * f ζ)) • _ = _
        rw [hfz, mul_zero, mul_zero, zero_smul]
      · refine (sec_expand P Bs hpl hk2 e he Ψ (qOf ζ hζ)).trans (Finset.sum_eq_zero fun σ _ => ?_)
        rw [hΨr]
        show (_ * ((if σ = ρ' then 1 else 0) * g ζ)) • _ = _
        rw [hg0 ζ hnK, mul_zero, mul_zero, zero_smul]
    have hRA' := hRA Wp Wq P Bs X d hH (Yr : ℂ) 1 0 c0 hc0 Φ Ψ hvan
    rw [hYs] at hRA'

    have hmA : MeasurableSet (Ann P) := (ann_open P).measurableSet
    have hI1 : ∫ ζ in Ann P, (((wR P.k P.TT ζ) ^ 2 : ℝ) : ℂ) *
          inner ℂ (B.hsVec ((X.t (Yr : ℂ) 1 0 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ)))
            (B.hsVec ((Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ))) =
        ∫ ζ in Ann P, star (x * (s l ρ' ρ ζ * f ζ)) * g ζ := by
      refine setIntegral_congr_fun hmA fun ζ hζ => ?_
      refine (hs_pair P Bs hpl hk2 e he (X.t (Yr : ℂ) 1 0 Φ) Ψ (qOf ζ hζ)).trans ?_
      rw [Finset.sum_eq_single ρ' (fun σ _ hσ => by rw [hΨr, if_neg hσ, zero_mul, mul_zero]) (by simp), hΨr,
        if_pos rfl, one_mul, hT1]
    have hI2 : ∫ ζ in Ann P, (((wR P.k P.TT ζ) ^ 2 : ℝ) : ℂ) *
          inner ℂ (B.hsVec ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ)))
            (B.hsVec ((X.t (Yr : ℂ) 0 1 Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ))) =
        ∫ ζ in Ann P, star (f ζ) * (x * (t l ρ ρ' ζ * g ζ)) := by
      refine setIntegral_congr_fun hmA fun ζ hζ => ?_
      refine (hs_pair P Bs hpl hk2 e he Φ (X.t (Yr : ℂ) 0 1 Ψ) (qOf ζ hζ)).trans ?_
      rw [Finset.sum_eq_single ρ (fun σ _ hσ => by rw [hΦr, if_neg hσ, zero_mul, star_zero, zero_mul]) (by simp),
        hΦr, if_pos rfl, one_mul, hT2]
    rw [hI1, hI2] at hRA'

    have hfc : Continuous f := (Complex.ofRealCLM.contDiff.comp hφ).continuous
    have hgcc : Continuous g := hgc.continuous
    have hIA : IntegrableOn (fun ζ => star (x * (s l ρ' ρ ζ * f ζ)) * g ζ) (Ann P) volume := by
      have hc : ContinuousOn (fun ζ => star (x * (s l ρ' ρ ζ * f ζ)) * g ζ) (Metric.closedBall ζ0 (2 * r)) :=
        ((continuous_star.comp_continuousOn
          (continuousOn_const.mul ((hsc.mono hK).mul hfc.continuousOn))).mul hgcc.continuousOn)
      exact (hc.integrableOn_compact (isCompact_closedBall _ _)).of_forall_sdiff_eq_zero hmA
        fun ζ hζ => by simp [hg0 ζ hζ.2]
    have hIB : IntegrableOn (fun ζ => star (f ζ) * (x * (t l ρ ρ' ζ * g ζ))) (Ann P) volume := by
      have hc : ContinuousOn (fun ζ => star (f ζ) * (x * (t l ρ ρ' ζ * g ζ))) (Metric.closedBall ζ0 (2 * r)) :=
        (continuous_star.comp hfc).continuousOn.mul
          (continuousOn_const.mul ((htc.mono hK).mul hgcc.continuousOn))
      exact (hc.integrableOn_compact (isCompact_closedBall _ _)).of_forall_sdiff_eq_zero hmA
        fun ζ hζ => by simp [hg0 ζ hζ.2]
    have hdiff : ∫ ζ in Ann P, (star (x * (s l ρ' ρ ζ * f ζ)) * g ζ - star (f ζ) * (x * (t l ρ ρ' ζ * g ζ))) = 0 := by
      rw [integral_sub hIA hIB, hRA', sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ann P) (fun ζ hζ => by
      rw [hφ0 ζ (fun h => hζ (hBr h)), zero_smul])]
    rw [← hdiff]
    refine setIntegral_congr_fun hmA fun ζ _ => ?_
    have hfs : star (f ζ) = f ζ := Complex.conj_ofReal _
    show (φ ζ) • (x * (star (s l ρ' ρ ζ) - t l ρ ρ' ζ)) = _
    rw [Complex.real_smul, star_mul', star_mul', hxs, hfs]
    have := hfg ζ
    rw [hfdef]
    simp only
    linear_combination (x * t l ρ ρ' ζ - x * star (s l ρ' ρ ζ)) * this
  ·
    obtain ⟨U0, hU0r, hU0p⟩ := exists_proj P Bs hpl hk2 e he d hk (fun _ => 1) contDiffOn_const ρ
    obtain ⟨V0, hV0r, hV0p⟩ := exists_proj P Bs hpl hk2 e he d hk (fun _ => 1) contDiffOn_const ρ'
    have hs0 : s l ρ' ρ ζ0 = 0 := by
      have h0 := blk_zero hRel hU U0
      have h1 := pj_pt P Bs hpl hk2 e he d hk ρ' ((d.SS l).1 ((NO.Pj d ρ).1 U0)) ρ' (qOf ζ0 hζ0)
      rw [h0, if_pos rfl, one_mul, Submodule.coe_zero, rawR_zero, hU0p,
        (ss_pt P Bs hpl hk2 e he d s t hst hL hl U0 ρ' (qOf ζ0 hζ0)).1,
        Finset.sum_eq_single ρ (fun σ _ hσ => by rw [hU0r, if_neg hσ, zero_mul, mul_zero]) (by simp), hU0r,
        if_pos rfl, one_mul, mul_one] at h1
      exact h1.symm
    have ht0 : t l ρ ρ' ζ0 = 0 := by
      have h0 := blk_zero_star hRel hU V0
      have h1 := pj_pt P Bs hpl hk2 e he d hk ρ ((star (d.SS l)).1 ((NO.Pj d ρ').1 V0)) ρ (qOf ζ0 hζ0)
      rw [h0, if_pos rfl, one_mul, Submodule.coe_zero, rawR_zero, hV0p,
        (ss_pt P Bs hpl hk2 e he d s t hst hL hl V0 ρ (qOf ζ0 hζ0)).2,
        Finset.sum_eq_single ρ' (fun σ _ hσ => by rw [hV0r, if_neg hσ, zero_mul, mul_zero]) (by simp), hV0r,
        if_pos rfl, one_mul, mul_one] at h1
      exact h1.symm
    rw [hs0, ht0, star_zero]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
