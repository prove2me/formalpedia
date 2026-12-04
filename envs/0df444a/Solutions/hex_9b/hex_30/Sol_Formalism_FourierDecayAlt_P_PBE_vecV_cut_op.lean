-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBE.vecV_cut_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:28.491246+00:00
-- url     : https://prove2.me/submissions/6f359356-eee0-4024-85c9-63b68a85178e

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Theorems.hex_58.hex_96.Thm_Formalism_FourierDecayAlt_P_PBE_vecV_tendsto
import Theorems.hex_62.hex_0b.Thm_Formalism_FourierDecayAlt_P_PBE_opApply_subGV
import Theorems.hex_3b.hex_44.Thm_Formalism_FourierDecayAlt_P_PBE_opApply_continuousOn
import Theorems.hex_e9.hex_6e.Thm_Formalism_FourierDecayAlt_P_PBE_opApply_bound
import Theorems.hex_54.hex_66.Thm_P2M_Formalism_FourierDecayAlt_P_PBE_ckOn_continuousOn__bd5734104d00
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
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
import Theorems.hex_17.hex_79.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_continuousOn
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_84.hex_3d.Thm_Formalism_FourierDecayAlt_P_JCx1_contDiff_Gf
import Theorems.hex_a7.hex_d1.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_nonneg
import Theorems.hex_58.hex_b9.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_cut_ccle
import Theorems.hex_5c.hex_b7.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_psi_cd
import Theorems.hex_f0.hex_0e.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_smooth_smul
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_62.hex_03.Thm_Formalism_FourierDecayAlt_P_JFxG_ckOn_Rw_top
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d2.hex_30.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_ckOn_Rw_top
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_50.hex_f9.Thm_Formalism_FourierDecayAlt_P_PBE_opApply_zero_near
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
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
import Theorems.hex_65.hex_62.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_clm_apply
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_d2.hex_52.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_gN_nonneg
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ea.hex_69.Thm_NFOne_nf
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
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
import Theorems.hex_2b.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_XI_gN_nonneg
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
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PBE
theorem _root_.solution : ∃ c₃ : ℝ, ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (q : C.LPt) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (cut : ℕ → B.Mat k r → ℂ) (nf : ℕ) (fib : Fin nf → B.Mat k r → C6.EndH Wp Wq) (o κ : ℕ)
    (Dop : B.DiffOp k r Wp Wq) (ε₀ A₁ bF : ℝ),
    (∀ j, C6.FibBound Bs (fib j)) → C6.InDDPlus Bs fib ∅ o κ Dop → 0 < ε₀ →
    (∀ g, Gf k r Bs.z Bs.z' g < ε₀ → F g = 0) → B.CkOn ⊤ (B.GV k r) F → B.CCle A₁ o F bF →
    (∀ n g, cut n g = 1 - P.JCx2.pdPsi ((n : ℝ) + 1) g) →
    c₃ * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) + 1) ≤
      A₁ - 1 - ((κ : ℝ) + 3 * ((r : ℝ) + 1) * o) →
    Tendsto (fun n => D.vecV Bs ν' m₀ (B.opApply Dop (fun g => cut n g • F g)) q) atTop
      (𝓝 (D.vecV Bs ν' m₀ (B.opApply Dop F) q)) := by
  obtain ⟨c₃, hc₃⟩ := vecV_tendsto
  refine ⟨c₃, ?_⟩
  intro k r Wp Wq _ _ _ _ _ Bs ν' m₀ q F cut nf fib o κ Dop ε₀ A₁ bF hfib hIn hε₀ hFv hFck hbF hcut hthr
  have hGPG : B.GPos Bs ⊆ B.GV k r := fun g hg => hg.1
  have hGc : Continuous (fun g : B.Mat k r => Gf k r Bs.z Bs.z' g) :=
    (Formalism.FourierDecayAlt.P.JCx1.contDiff_Gf Bs.z Bs.z').continuous
  have hFn : ∀ n : ℕ, (fun g => cut n g • F g) = F - fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g := by
    intro n; funext g; simp only [hcut, Pi.sub_apply, sub_smul, one_smul]
  have hbF0 : 0 ≤ bF := P.JCx2.pd_ccle_nonneg hbF
  obtain ⟨Kp, hKp0, hKp⟩ := P.JCx2.pd_cut_ccle (k := k) (r := r) (E := Wq →L[ℂ] Wp) o
  have hψ : ∀ n : ℕ, B.CCle (A₁ - 1) o (fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g)
      (Kp * bF / ((n : ℝ) + 1)) := fun n => hKp _ (by positivity) A₁ F bF hbF
  obtain ⟨K, hK0, hKb⟩ := opApply_bound Bs fib hfib hIn hε₀
  set e₀ : ℝ := (κ : ℝ) + 3 * ((r : ℝ) + 1) * o with he₀
  have hopen : IsOpen {x : B.Mat k r | Gf k r Bs.z Bs.z' x < ε₀} := isOpen_lt hGc continuous_const
  have hbd : ∀ (G : B.Mat k r → (Wq →L[ℂ] Wp)) (A' c : ℝ), B.CCle A' o G c →
      (∀ x, Gf k r Bs.z Bs.z' x < ε₀ → G x = 0) →
      ∀ g ∈ B.GPos Bs, ‖B.opApply Dop G g‖ ≤ K * c * B.gN g ^ (e₀ - A') := by
    intro G A' c hG hG0 g hg
    by_cases hgl : Gf k r Bs.z Bs.z' g < ε₀
    · rw [opApply_zero_near Dop hopen (fun x _ hx => hG0 x hx) g hg.1 hgl, norm_zero]
      exact mul_nonneg (mul_nonneg hK0 (P.JCx2.pd_ccle_nonneg hG)) (Real.rpow_nonneg (P.B6.gN_nonneg g) _)
    · exact hKb G A' c hG g hg.1 (not_lt.1 hgl)
  have hψ0 : ∀ (n : ℕ) x, Gf k r Bs.z Bs.z' x < ε₀ → P.JCx2.pdPsi ((n : ℝ) + 1) x • F x = 0 :=
    fun n x hx => by rw [hFv x hx, smul_zero]
  have hlen : ∀ T ∈ Dop, T.word.length ≤ o := by
    intro T hT
    obtain ⟨_, _, _, _, _, _, _, hl, _⟩ := hIn.2.2 T hT
    omega
  have hsplit : ∀ (n : ℕ), ∀ g ∈ B.GV k r, B.opApply Dop (fun g => cut n g • F g) g =
      B.opApply Dop F g - B.opApply Dop (fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g) g := by
    intro n g hg
    rw [hFn n]
    exact opApply_subGV Dop hlen hbF.1 (hψ n).1 g hg
  have hcont : ∀ G : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ⊤ (B.GV k r) G →
      ContinuousOn (B.opApply Dop G) (B.GPos Bs) := by
    intro G hG
    apply opApply_continuousOn
    intro T hT
    have h1 : ContinuousOn T.coef (B.GPos Bs) :=
      (ckOn_continuousOn' (fun g hg => hg.1) (hIn.1 T hT).1).mono
        (fun g hg => ⟨hg.1, hg.2, fun l hl => by simp at hl⟩)
    have h2 : ContinuousOn (B.Rw T.word G) (B.GPos Bs) :=
      (P.B5.ckOn_continuousOn (P.JFxG.ckOn_Rw_top hG T.word T.word_lie)).mono hGPG
    exact h1.clm_apply h2
  have hψck : ∀ n : ℕ, B.CkOn ⊤ (B.GV k r) (fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g) :=
    fun n => P.JCx2.pd_smooth_smul (P.JCx2.pd_psi_cd _) hFck
  set A' : ℝ := A₁ - 1 - e₀ with hA'
  set cF : ℝ := K * bF * (1 + Kp) with hcF
  have hcF0 : 0 ≤ cF := by positivity
  have hb0 : ∀ g ∈ B.GPos Bs, ‖B.opApply Dop F g‖ ≤ K * bF * B.gN g ^ (-A') := by
    intro g hg
    have hg1 := P.BetaSesquilinearity.gN_ge_one hg.1
    refine (hbd F A₁ bF hbF hFv g hg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le hg1 (by rw [hA']; linarith)
  have hbψ : ∀ (n : ℕ), ∀ g ∈ B.GPos Bs, ‖B.opApply Dop (fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g) g‖ ≤
      K * Kp * bF * B.gN g ^ (-A') * (1 / ((n : ℝ) + 1)) := by
    intro n g hg
    refine (hbd _ (A₁ - 1) _ (hψ n) (hψ0 n) g hg).trans (le_of_eq ?_)
    have e2 : e₀ - (A₁ - 1) = -A' := by rw [hA']; ring
    rw [e2]
    field_simp
  refine hc₃ k r Wp Wq Bs ν' m₀ q A' hthr
    (fun n => B.opApply Dop (fun g => cut n g • F g)) (B.opApply Dop F) cF hcF0
    (fun n => ((hcont F hFck).sub (hcont _ (hψck n))).congr (fun g hg => hsplit n g hg.1)) (hcont F hFck)
    (fun n g hg => ?_) (fun g hg => ?_) (fun g hg => ?_)
  · have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpw : 0 ≤ B.gN g ^ (-A') := Real.rpow_nonneg (P.B6.gN_nonneg g) _
    show ‖B.opApply Dop (fun g => cut n g • F g) g‖ ≤ cF * B.gN g ^ (-A')
    rw [hsplit n g hg.1]
    calc ‖B.opApply Dop F g - B.opApply Dop (fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g) g‖
        ≤ ‖B.opApply Dop F g‖ + ‖B.opApply Dop (fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g) g‖ :=
          norm_sub_le _ _
      _ ≤ K * bF * B.gN g ^ (-A') + K * Kp * bF * B.gN g ^ (-A') * (1 / ((n : ℝ) + 1)) :=
          add_le_add (hb0 g hg) (hbψ n g hg)
      _ ≤ K * bF * B.gN g ^ (-A') + K * Kp * bF * B.gN g ^ (-A') * 1 := by
          have : 0 ≤ K * Kp * bF * B.gN g ^ (-A') := by positivity
          nlinarith
      _ = cF * B.gN g ^ (-A') := by rw [hcF]; ring
  · refine (hb0 g hg).trans ?_
    have hpw : 0 ≤ B.gN g ^ (-A') := Real.rpow_nonneg (P.B6.gN_nonneg g) _
    have : K * bF ≤ cF := by
      rw [hcF]
      have : 0 ≤ K * bF := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hpw
  · have hz : Tendsto (fun n : ℕ => B.opApply Dop (fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g) g) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun n => hbψ n g hg) ?_
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K * Kp * bF * B.gN g ^ (-A'))
      simpa using this
    have e3 : (fun n : ℕ => B.opApply Dop (fun g => cut n g • F g) g) =
        fun n : ℕ => B.opApply Dop F g - B.opApply Dop (fun g => P.JCx2.pdPsi ((n : ℝ) + 1) g • F g) g :=
      funext fun n => hsplit n g hg.1
    show Tendsto (fun n : ℕ => B.opApply Dop (fun g => cut n g • F g) g) atTop (𝓝 (B.opApply Dop F g))
    rw [e3]
    simpa using (tendsto_const_nhds (x := B.opApply Dop F g)).sub hz
end Formalism.FourierDecayAlt.P.PBE
