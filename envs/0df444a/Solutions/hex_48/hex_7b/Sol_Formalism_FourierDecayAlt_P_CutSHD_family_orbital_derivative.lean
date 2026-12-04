-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSHD.family_orbital_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:18:14.582+00:00
-- url     : https://prove2.me/submissions/696856be-66b7-4af7-9f2b-2e64044893e1

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_d2.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFOK
import Definitions.hex_2c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamDeriv
import Definitions.hex_4f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHCellTie
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_f4.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaConjOfParts
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
import Definitions.hex_ff.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFDeriv
import Theorems.hex_18.hex_60.Thm_Formalism_FourierDecayAlt_P_CutSHD_fam_bound
import Theorems.hex_6f.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutSHD_norm_le_rho
import Theorems.hex_34.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutSHD_jf_hasDerivAt
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_59.hex_6b.Thm_CCRuleCW_sup_le_gN
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_7f.hex_9a.Thm_Formalism_FourierDecayAlt_P5_Rad_wCell_mem_omPlus
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_9f.hex_d6.Thm_Formalism_FourierDecayAlt_P_B5_GV_closed
import Theorems.hex_60.hex_4a.Thm_Formalism_FourierDecayAlt_P_B5_rho_norm_le
import Theorems.hex_1c.hex_52.Thm_Formalism_FourierDecayAlt_P_B7_sgs_mem
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_3f.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBF_wCell_mul_GV
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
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
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_41.hex_9b.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Asm_sup_le_gN
import Theorems.hex_b6.hex_cd.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_gN_cont
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_74.hex_f1.Thm_Formalism_FourierDecayAlt_P_family_derivative
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_f0.hex_26.Thm_PI_UnitaryGroupMassFormula_DLm_gN_cont
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_bb.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_gN_cont
import Theorems.hex_49.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_inv_mul
import Theorems.hex_5b.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_gN_cont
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


section
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSHD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.CutSH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section core
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end core
end Formalism.FourierDecayAlt.P.CutSHD
namespace Formalism.FourierDecayAlt.P.CutSHD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.CutSH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private theorem gN_pos_of_mem_GV {k r : ℕ} {g : B.Mat k r} (hg : g ∈ B.GV k r) : 0 < B.gN g := by
  have h1 : g⁻¹ * g = 1 := ReciprocityTheory.ChartRestriction.DS.Xi.StepA.UH_inv_mul k r hg
  have hne : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    exact zero_ne_one h1
  exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (WeakDominationMajorants.Asm.sup_le_gN g)
private theorem exists_bound_gN_rpow_on_compact {k r : ℕ} {S : Set (B.Mat k r)} (hS : IsCompact S) (A : ℝ) :
    ∃ R, ∀ g ∈ S ∩ B.GV k r, B.gN g ^ A ≤ R := by
  have hc : Continuous fun g : B.Mat k r => B.gN g := WeakDominationMajorants.NInt.gN_cont k r
  obtain ⟨R, hR⟩ := (hS.inter_right B5.GV_closed).exists_bound_of_continuousOn
    (f := fun g : B.Mat k r => B.gN g ^ A) (fun g hg =>
      ((Real.continuousAt_rpow_const _ _ (Or.inl (gN_pos_of_mem_GV hg.2).ne')).comp
        hc.continuousAt).continuousWithinAt)
  exact ⟨R, fun g hg => (le_abs_self _).trans (by simpa using hR g hg)⟩
private theorem inCC_of_ckOn_zero_compact_support_bounded {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : B.Mat k r → E} (hck : B.CkOn 0 (B.GV k r) F) {C : Set (B.Mat k r)} (hC : IsCompact C)
    (hsupp : ∀ γ, F γ ≠ 0 → γ ∈ C) {M : ℝ} (hM : ∀ γ ∈ C ∩ B.GV k r, ‖F γ‖ ≤ M) (A : ℝ) :
    B.InCC A 0 F := by
  obtain ⟨R, hR⟩ := exists_bound_gN_rpow_on_compact hC A
  refine ⟨max R 0 * max M 0, hck, ?_⟩
  intro u v _ _ hlen g hg
  have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hu hv
  have e : B.dLR [] [] F = F := by simp [B.dLR, B.Rw]
  rw [e]
  by_cases hF : F g = 0
  · rw [hF, norm_zero, mul_zero]
    exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  · have hgC : g ∈ C := hsupp g hF
    exact mul_le_mul ((hR g ⟨hgC, hg⟩).trans (le_max_left _ _)) ((hM g ⟨hgC, hg⟩).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
private theorem ckOn_zero_GV_of_locally_smooth_family {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : ℂ → B.Mat k r → E) (u : ℂ)
    (hloc : ∀ γ₀ ∈ B.GV k r, ∃ (U : Set (ℂ × B.Mat k r)) (f : ℂ × B.Mat k r → E),
      IsOpen U ∧ (u, γ₀) ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ ∀ p ∈ U, p.2 ∈ B.GV k r → H p.1 p.2 = f p) :
    B.CkOn 0 (B.GV k r) (H u) := by
  intro g₀ hg₀
  obtain ⟨U, f, hU, hmem, hf, hHf⟩ := hloc g₀ hg₀
  have hc : ContDiff ℝ ∞ fun γ : B.Mat k r => (u, γ) := contDiff_const.prodMk contDiff_id
  refine ⟨(fun γ => (u, γ)) ⁻¹' U, fun γ => f (u, γ), hU.preimage hc.continuous, hmem, ?_, ?_⟩
  · exact (hf.comp hc.contDiffOn (fun γ hγ => hγ)).of_le (by exact_mod_cast (le_top : (0 : ℕ∞) ≤ ⊤))
  · intro γ hγ hγGV
    exact hHf (u, γ) hγ hγGV
private theorem ckOn_zero_GV_of_continuous {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : B.Mat k r → E} (h : Continuous F) : B.CkOn 0 (B.GV k r) F := by
  intro g₀ _
  exact ⟨Set.univ, F, isOpen_univ, trivial, (contDiff_zero.mpr h).contDiffOn, fun _ _ _ => rfl⟩
end Formalism.FourierDecayAlt.P.CutSHD
end
end

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSHD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.CutSH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutSHD
theorem _root_.solution : CutSH.FamJFDeriv := by
  intro Wp Wq _ _ _ _ _ _ P T _ _ j _ _ G hG t ht x hx v
  have hG' : GoodFam T j (famP j G v) := family_derivative Wp Wq P T j G hG v
  obtain ⟨hGl, hGs⟩ := hG
  obtain ⟨hGl', hGs'⟩ := hG'
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hδ : 0 < ‖t‖ / 2 := by positivity
  have hK : IsCompact (Metric.closedBall t (‖t‖ / 2)) := isCompact_closedBall t _
  have hK0 : ∀ u ∈ Metric.closedBall t (‖t‖ / 2), u ≠ 0 := by
    intro u hu h0
    rw [h0, Metric.mem_closedBall, dist_zero_left] at hu
    linarith
  have htK : t ∈ Metric.closedBall t (‖t‖ / 2) := Metric.mem_closedBall_self hδ.le
  obtain ⟨C₁, hC₁, _ε₁, _hε₁, hC₁s⟩ := hGs _ hK hK0
  obtain ⟨C₂, hC₂, _ε₂, _hε₂, hC₂s⟩ := hGs' _ hK hK0
  obtain ⟨M₁, -, hM₁⟩ := fam_bound G hK hC₁ (fun t₀ ht₀ γ₀ hγ₀ => by
    obtain ⟨U, f, hU, hm, hf, he⟩ := hGl t₀ (hK0 t₀ ht₀) γ₀ hγ₀.2
    exact ⟨U, f, hU, hm, hf.continuousOn, he⟩)
  obtain ⟨M₂, -, hM₂⟩ := fam_bound (famP j G v) hK hC₂ (fun t₀ ht₀ γ₀ hγ₀ => by
    obtain ⟨U, f, hU, hm, hf, he⟩ := hGl' t₀ (hK0 t₀ ht₀) γ₀ hγ₀.2
    exact ⟨U, f, hU, hm, hf.continuousOn, he⟩)
  unfold resG
  set γ₀ := wCell P.k (P.r - (j + 1)) (Fin.last (P.r - (j + 1))) x.1 * x.2 with hγ₀
  have hγ : γ₀ ∈ JF.Om P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z' :=
    ⟨PBF.wCell_mul_GV hx.1 hx.2.1,
      Rad.wCell_mem_omPlus (T.bs (j + 1)).z_mem (T.bs (j + 1)).z'_mem hx.1 hx.2.1 hx.2.2⟩
  have hGcc : ∀ u ∈ Metric.closedBall t (‖t‖ / 2), ∀ A : ℝ, B.InCC A 0 (G u) := fun u hu A =>
    inCC_of_ckOn_zero_compact_support_bounded (ckOn_zero_GV_of_locally_smooth_family G u (fun γ' hγ' => hGl u (hK0 u hu) γ' hγ')) hC₁
      (fun γ h => (hC₁s u hu γ h).1) (fun γ hγ' => hM₁ u hu γ hγ') A
  have hG'cc : ∀ A : ℝ, B.InCC A 0 (famP j G v t) := fun A =>
    inCC_of_ckOn_zero_compact_support_bounded (ckOn_zero_GV_of_locally_smooth_family (famP j G v) t (fun γ' hγ' => hGl' t ht γ' hγ')) hC₂
      (fun γ h => (hC₂s t htK γ h).1) (fun γ hγ' => hM₂ t htK γ hγ') A
  have hd : ∀ γ ∈ B.GV P.k (P.r - (j + 1)), ∀ u ∈ Metric.closedBall t (‖t‖ / 2),
      ∃ L : ℂ →L[ℝ] (Wq →L[ℂ] Wp), HasFDerivAt (fun w => G w γ) L u ∧ L v = famP j G v u γ := by
    intro γ hγ' u hu
    obtain ⟨U, f, hU, hm, hf, he⟩ := hGl u (hK0 u hu) γ hγ'
    have hc : Continuous fun w : ℂ => (w, γ) := continuous_id.prodMk continuous_const
    have hev : (fun w => G w γ) =ᶠ[𝓝 u] fun w => f (w, γ) := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hm)] with w hw
      exact he (w, γ) hw hγ'
    have hfd : DifferentiableAt ℝ f (u, γ) :=
      (hf.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)
    have hdiff : DifferentiableAt ℝ (fun w => G w γ) u :=
      (hfd.comp u (differentiableAt_id.prodMk (differentiableAt_const γ))).congr_of_eventuallyEq hev
    refine ⟨fderiv ℝ (fun w => G w γ) u, hdiff.hasFDerivAt, ?_⟩
    simp only [famP, Set.indicator_of_mem hγ']
  obtain ⟨Φ, hΦcc, c, hdom⟩ : ∃ Φ : B.Mat P.k (P.r - (j + 1)) → (Wq →L[ℂ] Wp), (∀ A : ℝ, B.InCC A 0 Φ) ∧
      ∃ c : ℝ, ∀ u ∈ Metric.closedBall t (‖t‖ / 2), ∀ p, (T.bs (j + 1)).inSS p →
        ‖B.rho (T.bs (j + 1)) p (famP j G v u) γ₀‖ ≤ c * ‖B.rho (T.bs (j + 1)) p Φ γ₀‖ := by
    rcases subsingleton_or_nontrivial (Wq →L[ℂ] Wp) with hs | hs
    · refine ⟨0, fun A => inCC_of_ckOn_zero_compact_support_bounded (ckOn_zero_GV_of_continuous continuous_const) isCompact_empty
        (fun γ h => (h rfl).elim) (M := 0) (fun γ hγ' => hγ'.1.elim) A, 0, ?_⟩
      intro u _ p _
      rw [@Subsingleton.elim _ hs (B.rho (T.bs (j + 1)) p (famP j G v u) γ₀) 0]
      simp
    · obtain ⟨A₁, hA₁⟩ := exists_norm_eq (Wq →L[ℂ] Wp) (zero_le_one' ℝ)
      set C₃ : Set (B.Mat P.k (P.r - (j + 1))) := insert 1 (C₁ ∪ C₂) with hC₃
      have hC₃c : IsCompact C₃ := (hC₁.union hC₂).insert 1
      set φ : B.Mat P.k (P.r - (j + 1)) → ℝ := fun y => max 0 (1 - Metric.infDist y C₃) with hφ
      have hφc : Continuous φ :=
        continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt C₃))
      have hφ1 : ∀ y, φ y ≤ 1 := fun y =>
        max_le zero_le_one (by linarith [Metric.infDist_nonneg (x := y) (s := C₃)])
      have hφ0 : ∀ y, 0 ≤ φ y := fun y => le_max_left _ _
      have hφC : ∀ y ∈ C₃, φ y = 1 := fun y hy => by simp [hφ, Metric.infDist_zero_of_mem hy]
      refine ⟨fun y => φ y • A₁, fun A => inCC_of_ckOn_zero_compact_support_bounded (F := fun y => φ y • A₁) (ckOn_zero_GV_of_continuous (hφc.smul continuous_const))
        (hC₃c.cthickening (r := 1)) ?_ (M := 1) ?_ A, max M₂ 0, ?_⟩
      · intro γ hγ'
        have hφne : φ γ ≠ 0 := fun h => hγ' (by simp [h])
        have hlt : Metric.infDist γ C₃ < 1 := by
          by_contra hh
          push_neg at hh
          exact hφne (max_eq_left (by linarith))
        obtain ⟨y, hy, hdy⟩ := (Metric.infDist_lt_iff ⟨1, Set.mem_insert _ _⟩).mp hlt
        exact Metric.mem_cthickening_of_dist_le γ y 1 C₃ hy hdy.le
      · intro γ _
        rw [norm_smul, hA₁, mul_one, Real.norm_eq_abs, abs_of_nonneg (hφ0 γ)]
        exact hφ1 γ
      · intro u hu p hin
        have hy := B7.sgs_mem (T.bs (j + 1)) hin hγ.1
        refine (B5.rho_norm_le (T.bs (j + 1)) hin _ _).trans ?_
        have hΦy := norm_le_rho (T.bs (j + 1)) hin ((fun y => φ y • A₁) (B.sgs p γ₀))
        by_cases hz : famP j G v u (B.sgs p γ₀) = 0
        · rw [hz, norm_zero]
          exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
        · have hmem : B.sgs p γ₀ ∈ C₂ := (hC₂s u hu _ hz).1
          have h1 : ‖famP j G v u (B.sgs p γ₀)‖ ≤ max M₂ 0 :=
            (hM₂ u hu _ ⟨hmem, hy⟩).trans (le_max_left _ _)
          have h2 : ‖(fun y => φ y • A₁) (B.sgs p γ₀)‖ = 1 := by
            simp only [norm_smul, hA₁, mul_one, Real.norm_eq_abs]
            rw [hφC _ (Set.mem_insert_of_mem _ (Or.inr hmem))]
            simp
          calc ‖famP j G v u (B.sgs p γ₀)‖ ≤ max M₂ 0 * 1 := by rw [mul_one]; exact h1
            _ = max M₂ 0 * ‖(fun y => φ y • A₁) (B.sgs p γ₀)‖ := by rw [h2]
            _ ≤ max M₂ 0 * ‖B.rho (T.bs (j + 1)) p (fun y => φ y • A₁) γ₀‖ :=
                mul_le_mul_of_nonneg_left hΦy (le_max_right _ _)
  have hJ := jf_hasDerivAt (T.bs (j + 1)) G (famP j G v) t v hδ hγ hGcc hG'cc hd Φ hΦcc c hdom
  first
    | exact ((hasDerivAt_const (0 : ℝ) (_ : ℂ)).smul hJ).congr_deriv (by simp)
    | exact ((hasDerivAt_const (0 : ℝ) (_ : ℝ)).smul hJ).congr_deriv (by simp)
end Formalism.FourierDecayAlt.P.CutSHD
