-- Prove2me | solution 1 for GlobalTheory.HatNF.mulG_ckOn_inCC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:48:13.084474+00:00
-- url     : https://prove2.me/submissions/6b0eeaa7-0407-4764-9a49-98309c8b2a7e

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedDerivBddOfEventuallyConst
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_af.hex_0a.Thm_CCRuleCW_dLR_eq
import Theorems.hex_67.hex_24.Thm_CCRuleCW_gN_pos
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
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
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
import Theorems.hex_b8.hex_c8.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_gf_pd
import Theorems.hex_1e.hex_2f.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_poly_H
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_db.hex_59.Thm_Formalism_FourierDecayAlt_P_B4_dLR_eq
import Theorems.hex_a6.hex_85.Thm_Formalism_FourierDecayAlt_P_B6_gN_pos
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_11.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_pos
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_c6.hex_22.Thm_Formalism_FourierDecayAlt_P_CutBP_pd_good_Gpow
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_84.hex_3d.Thm_Formalism_FourierDecayAlt_P_JCx1_contDiff_Gf
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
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
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_a5.hex_59.Thm_Formalism_FourierDecayAlt_P_SmoothnessOrderArithmetic_gN_pos
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one
import Theorems.hex_53.hex_c3.Thm_PI_PolynomialProperness_GN_gN_pos
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_b1.hex_e6.Thm_PI_UnitaryCorollaryDerivatives_cC_bound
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
namespace GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open MeasureTheory in
open scoped ContDiff in
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
private theorem exists_smooth_bounded_derivs_eq_pow_mul_of_cutPow {e : ℕ} {φ : ℝ → ℝ} (hφ : _root_.GlobalTheory.HatNF.CutPow e φ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ q : ℕ, ∃ c, ∀ x, ‖iteratedDeriv q h x‖ ≤ c) ∧
      ∀ x, φ x = x ^ e * h x := by
  unfold _root_.GlobalTheory.HatNF.CutPow at hφ
  obtain ⟨hφs, ⟨δ, hδ, hφ0⟩, a, R, hφR⟩ := hφ
  have hzero : ∀ x < δ, (fun y => φ y / y ^ e) =ᶠ[nhds x] fun _ => (0 : ℝ) := fun x hx =>
    (eventually_lt_nhds hx).mono fun y hy => by
      show φ y / y ^ e = 0
      rw [hφ0 y hy, zero_div]
  have hconst : ∀ x, max R δ < x → (fun y => φ y / y ^ e) =ᶠ[nhds x] fun _ => a := fun x hx =>
    (eventually_gt_nhds hx).mono fun y hy => by
      have hy0 : 0 < y := hδ.trans (lt_of_le_of_lt (_root_.le_max_right _ _) hy)
      have hy1 : φ y = a * y ^ e := hφR y ((_root_.le_max_left _ _).trans hy.le)
      simp only
      rw [hy1, mul_div_assoc, div_self (pow_ne_zero _ hy0.ne'), mul_one]
  have hsmooth : ContDiff ℝ ∞ (fun y => φ y / y ^ e) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x δ with hx | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero x hx)
    · exact hφs.contDiffAt.div (contDiffAt_id.pow e) (pow_ne_zero _ (hδ.trans_le hx).ne')
  refine ⟨fun y => φ y / y ^ e, hsmooth, fun q => ?_, fun x => ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc δ (max R δ))).exists_bound_of_continuousOn
      (hsmooth.continuous_iteratedDeriv q (WithTop.coe_le_coe.mpr le_top)).continuousOn
    refine ⟨max C (max |a| 0), fun x => ?_⟩
    rcases lt_or_ge x δ with hx | hx
    · rw [(hzero x hx).iteratedDeriv_eq, iteratedDeriv_const]
      split_ifs <;> rw [norm_zero] <;> exact (_root_.le_max_right _ _).trans (_root_.le_max_right _ _)
    rcases le_or_gt x (max R δ) with hx' | hx'
    · exact (hC x ⟨hx, hx'⟩).trans (_root_.le_max_left _ _)
    · rw [(hconst x hx').iteratedDeriv_eq, iteratedDeriv_const]
      split_ifs
      · rw [Real.norm_eq_abs]; exact (_root_.le_max_left _ _).trans (_root_.le_max_right _ _)
      · rw [norm_zero]; exact (_root_.le_max_right _ _).trans (_root_.le_max_right _ _)
  · rcases lt_or_ge x δ with hx | hx
    · show φ x = x ^ e * (φ x / x ^ e)
      rw [hφ0 x hx, zero_div, mul_zero]
    · have hx0 : x ^ e ≠ 0 := pow_ne_zero _ (hδ.trans_le hx).ne'
      show φ x = x ^ e * (φ x / x ^ e)
      rw [mul_comm, div_mul_cancel₀ (φ x) hx0]
open MeasureTheory in
open scoped ContDiff in
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
private theorem ckOn_smul_of_ckOn_infinite {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : _root_.Formalism.FourierDecayAlt.B.Mat k r → ℂ} (hc : ContDiff ℝ ∞ c) {F : _root_.Formalism.FourierDecayAlt.B.Mat k r → E} (n : ℕ∞)
    (hF : _root_.Formalism.FourierDecayAlt.B.CkOn ⊤ (_root_.Formalism.FourierDecayAlt.B.GV k r) F) : _root_.Formalism.FourierDecayAlt.B.CkOn n (_root_.Formalism.FourierDecayAlt.B.GV k r) (fun g => c g • F g) := by
  unfold _root_.Formalism.FourierDecayAlt.B.CkOn at hF ⊢
  intro g₀ hg₀
  obtain ⟨U, F', hU, hgU, hF', hEq⟩ := hF g₀ hg₀
  refine ⟨U, fun g => c g • F' g, hU, hgU, ?_, fun g hgU hg => by simp only [hEq g hgU hg]⟩
  exact (hc.contDiffOn.smul hF').of_le (WithTop.coe_le_coe.mpr le_top)
open MeasureTheory in
open scoped ContDiff in
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
private theorem inCC_real_smul_comp_Gf_of_inCC {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (z z' : Fin (2 * r + k + 1) → ℂ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hb : ∀ q : ℕ, ∃ c, ∀ x, ‖iteratedDeriv q h x‖ ≤ c)
    {f : _root_.Formalism.FourierDecayAlt.B.Mat k r → Wq →L[ℂ] Wp} {A : ℝ} {m : ℕ} (hf : _root_.Formalism.FourierDecayAlt.B.CkOn ⊤ (_root_.Formalism.FourierDecayAlt.B.GV k r) f)
    (hA : _root_.Formalism.FourierDecayAlt.B.InCC A m f) :
    _root_.Formalism.FourierDecayAlt.B.InCC (A - (2 * (r : ℝ) + 2) * m) m (fun g => ((h (_root_.Formalism.QuantumDeterminants.Gf k r z z' g) : ℝ) : ℂ) • f g) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 0 + ρ := ⟨r, (zero_add r).symm⟩
  have hcd : ContDiff ℝ ∞ (fun g => ((h (_root_.Formalism.QuantumDeterminants.Gf k (0 + ρ) z z' g) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hh.comp (_root_.Formalism.FourierDecayAlt.P.JCx1.contDiff_Gf z z'))
  obtain ⟨M, hM⟩ := _root_.Formalism.FourierDecayAlt.P.AdmissibleLieWords.poly_H (_root_.Formalism.FourierDecayAlt.P.AdmissibleLieWords.gf_pd k (0 + ρ) z z') m
  obtain ⟨K, hK0, hK⟩ := _root_.PI.UnitaryCorollaryDerivatives.CRH.main (fun g => _root_.Formalism.QuantumDeterminants.Gf k (0 + ρ) z z' g) h
    (fun _ => 2 * (0 + ρ) + 2) m M (_root_.Formalism.FourierDecayAlt.P.JCx1.contDiff_Gf z z') hh hb (fun w hw hne g hg => by
      have hp : _root_.PI.UnitaryCorollaryDerivatives.CRH.cs (fun _ => 2 * (0 + ρ) + 2) w = (2 * (0 + ρ) + 2) * w.length := by
        simp only [_root_.PI.UnitaryCorollaryDerivatives.CRH.cs, List.map_const', List.sum_replicate, smul_eq_mul]
        ring
      rw [hp]
      exact hM w hw hne g hg) m 0
  have hWB : _root_.PI.UnitaryCorollaryDerivatives.WB (fun X => _root_.PI.UnitaryCorollaryDerivatives.costP k 0 ρ X + (2 * (0 + ρ) + 2))
      (fun g => ((h (_root_.Formalism.QuantumDeterminants.Gf k (0 + ρ) z z' g) : ℝ) : ℂ)) (m + 0) K 0 := by
    unfold _root_.PI.UnitaryCorollaryDerivatives.WB
    intro u v hu hv huv g hg
    rw [_root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.dLR_eq]
    have hadm : _root_.PI.UnitaryCorollaryDerivatives.CRH.admitted m (_root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wL u ++ _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wR v) := ⟨u, v, hu, hv, huv, rfl⟩
    have hlen : (_root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wL u ++ _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wR v).length ≤ m := by
      simp only [_root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wL, _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wR, List.length_append, List.length_map]; omega
    have hK1 := hK _ hadm hlen g hg
    simp only [iteratedDeriv_zero] at hK1
    have hn : _root_.PI.UnitaryCorollaryDerivatives.CRH.cs (fun _ => 2 * (0 + ρ) + 2) (_root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wL u ++ _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wR v) ≤
        (List.map (fun X => _root_.PI.UnitaryCorollaryDerivatives.costP k 0 ρ X + (2 * (0 + ρ) + 2)) (u ++ v)).sum := by
      simp only [_root_.PI.UnitaryCorollaryDerivatives.CRH.cs, _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wL, _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wR, List.map_append, List.map_map, List.sum_append,
        List.sum_map_add, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul,
        List.length_map]
      omega
    calc _ ≤ K * _root_.Formalism.FourierDecayAlt.B.gN g ^ _root_.PI.UnitaryCorollaryDerivatives.CRH.cs (fun _ => 2 * (0 + ρ) + 2) (_root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wL u ++ _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wR v) := hK1
      _ = K * _root_.Formalism.FourierDecayAlt.B.gN g ^ ((_root_.PI.UnitaryCorollaryDerivatives.CRH.cs (fun _ => 2 * (0 + ρ) + 2) (_root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wL u ++ _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.wR v) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (_root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.gN_ge_one hg)
          (by linarith [(Nat.cast_le (α := ℝ)).mpr hn])) hK0
  obtain ⟨CΨ, hCΨ0, hCΨ⟩ := _root_.PI.UnitaryCorollaryDerivatives.cC_bound (j := 0) (ρ := ρ) (E := Wq →L[ℂ] Wp) (Q := m) (o := 0)
    (mm₀ := m) (A₀ := A) hcd hWB (w := []) (fun X hX => nomatch hX) (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨c, hc⟩ := id hA
  have hc' := hc
  unfold _root_.Formalism.FourierDecayAlt.B.InCC
  refine ⟨CΨ * c, ?_⟩
  unfold _root_.Formalism.FourierDecayAlt.B.CCle at hc ⊢
  refine ⟨ckOn_smul_of_ckOn_infinite hcd _ hf, fun u v hu hv huv g hg => ?_⟩
  have hIW : ∀ w : List (_root_.Formalism.FourierDecayAlt.B.Mat k (0 + ρ)), (∀ X ∈ w, _root_.Formalism.FourierDecayAlt.B.unitLie k (0 + ρ) X) → _root_.Formalism.FourierDecayAlt.U.unitP k 0 ρ w :=
    fun w hw X hX => ⟨⟨(hw X hX).1, fun i b hb' _ => absurd hb' (Nat.not_lt_zero _)⟩, (hw X hX).2⟩
  have hB : ‖_root_.Formalism.FourierDecayAlt.B.dLR u v (fun g => ((h (_root_.Formalism.QuantumDeterminants.Gf k (0 + ρ) z z' g) : ℝ) : ℂ) • f g) g‖ ≤
      CΨ * c * _root_.Formalism.FourierDecayAlt.B.gN g ^ ((0 : ℕ) * ((0 : ℕ) : ℝ) + ((2 * (0 + ρ) + 2 : ℕ) : ℝ) * ((m + 0 : ℕ) : ℝ) - A) :=
    hCΨ f c hc' u v (hIW u hu) (hIW v hv) huv g hg
  have hpos := _root_.Formalism.FourierDecayAlt.P.BetaSesquilinearity.gN_pos hg
  calc _root_.Formalism.FourierDecayAlt.B.gN g ^ (A - (2 * ((0 + ρ : ℕ) : ℝ) + 2) * m) *
        ‖_root_.Formalism.FourierDecayAlt.B.dLR u v (fun g => ((h (_root_.Formalism.QuantumDeterminants.Gf k (0 + ρ) z z' g) : ℝ) : ℂ) • f g) g‖
      ≤ _root_.Formalism.FourierDecayAlt.B.gN g ^ (A - (2 * ((0 + ρ : ℕ) : ℝ) + 2) * m) *
        (CΨ * c * _root_.Formalism.FourierDecayAlt.B.gN g ^ ((0 : ℕ) * ((0 : ℕ) : ℝ) + ((2 * (0 + ρ) + 2 : ℕ) : ℝ) * ((m + 0 : ℕ) : ℝ) - A)) :=
        mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hpos.le _)
    _ = CΨ * c := by
        rw [mul_comm, mul_assoc, ← Real.rpow_add hpos]
        have h0 : ((0 : ℕ) * ((0 : ℕ) : ℝ) + ((2 * (0 + ρ) + 2 : ℕ) : ℝ) * ((m + 0 : ℕ) : ℝ) - A) +
            (A - (2 * ((0 + ρ : ℕ) : ℝ) + 2) * m) = 0 := by
          simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          ring
        rw [h0, Real.rpow_zero, mul_one]
end
end GlobalTheory.HatNF
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open MeasureTheory
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.HatNF
namespace _root_.GlobalTheory.HatNF
theorem _root_.solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : _root_.Formalism.FourierDecayAlt.M.Par) (Bs : _root_.Formalism.FourierDecayAlt.B.RealPlaceData P.k P.r Wp Wq), ∀ (e m : ℕ) (φ : ℝ → ℝ)
    (f : _root_.Formalism.FourierDecayAlt.B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A : ℝ), _root_.GlobalTheory.HatNF.CutPow e φ →
    _root_.Formalism.FourierDecayAlt.B.CkOn ⊤ (_root_.Formalism.FourierDecayAlt.B.GV P.k P.r) f → _root_.Formalism.FourierDecayAlt.B.InCC A m f →
    _root_.Formalism.FourierDecayAlt.B.CkOn ⊤ (_root_.Formalism.FourierDecayAlt.B.GV P.k P.r) (_root_.GlobalTheory.HatNF.mulG Bs φ f) ∧
      _root_.Formalism.FourierDecayAlt.B.InCC (A - (2 * (P.r : ℝ) + 2) * ((e : ℝ) + m)) m (_root_.GlobalTheory.HatNF.mulG Bs φ f) := by
  intro Wp Wq _ _ _ _ _ _ P Bs e m φ f A hφ hf hA
  have hval : _root_.GlobalTheory.HatNF.mulG Bs φ f =
      fun g => ((φ (_root_.Formalism.QuantumDeterminants.Gf P.k P.r Bs.z Bs.z' g) : ℝ) : ℂ) • f g := rfl
  obtain ⟨h, hh, hb, hφh⟩ := exists_smooth_bounded_derivs_eq_pow_mul_of_cutPow hφ
  have hφs : ContDiff ℝ ∞ φ := by
    unfold _root_.GlobalTheory.HatNF.CutPow at hφ
    exact hφ.1
  have hfun : _root_.GlobalTheory.HatNF.mulG Bs φ f = fun g =>
      ((_root_.Formalism.QuantumDeterminants.Gf P.k P.r Bs.z Bs.z' g ^ e : ℝ) : ℂ) •
        (((h (_root_.Formalism.QuantumDeterminants.Gf P.k P.r Bs.z Bs.z' g) : ℝ) : ℂ) • f g) := by
    rw [hval]
    funext g
    rw [smul_smul, ← Complex.ofReal_mul, ← hφh]
  refine ⟨?_, ?_⟩
  · rw [hval]
    exact ckOn_smul_of_ckOn_infinite (c := fun g => ((φ (_root_.Formalism.QuantumDeterminants.Gf P.k P.r Bs.z Bs.z' g) : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (hφs.comp (_root_.Formalism.FourierDecayAlt.P.JCx1.contDiff_Gf Bs.z Bs.z'))) ⊤ hf
  · rw [hfun]
    obtain ⟨c, hc⟩ := inCC_real_smul_comp_Gf_of_inCC Bs.z Bs.z' hh hb hf hA
    have hpd := (show (∀ F : _root_.Formalism.FourierDecayAlt.B.Mat P.k P.r → Wq →L[ℂ] Wp, _root_.Formalism.FourierDecayAlt.B.CkOn ⊤ (_root_.Formalism.FourierDecayAlt.B.GV P.k P.r) F →
        _root_.Formalism.FourierDecayAlt.B.CkOn ⊤ (_root_.Formalism.FourierDecayAlt.B.GV P.k P.r)
          (fun g => ((_root_.Formalism.QuantumDeterminants.Gf P.k P.r Bs.z Bs.z' g ^ e : ℝ) : ℂ) • F g)) ∧
      ∀ (A' : ℝ) (m' : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : _root_.Formalism.FourierDecayAlt.B.Mat P.k P.r → Wq →L[ℂ] Wp) (b : ℝ),
        _root_.Formalism.FourierDecayAlt.B.CCle (A' + (((2 * P.r + 2) * e : ℕ) : ℝ)) m' F b →
          _root_.Formalism.FourierDecayAlt.B.CCle A' m' (fun g => ((_root_.Formalism.QuantumDeterminants.Gf P.k P.r Bs.z Bs.z' g ^ e : ℝ) : ℂ) • F g) (K * b) from
      _root_.Formalism.FourierDecayAlt.P.CutBP.pd_good_Gpow (Wp := Wp) (Wq := Wq) Bs.z Bs.z' e).2
    obtain ⟨K, -, hK⟩ := hpd (A - (2 * (P.r : ℝ) + 2) * ((e : ℝ) + m)) m
    refine ⟨K * c, hK _ c ?_⟩
    have hA' : A - (2 * (P.r : ℝ) + 2) * ((e : ℝ) + m) + (((2 * P.r + 2) * e : ℕ) : ℝ) =
        A - (2 * (P.r : ℝ) + 2) * m := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hA']
    exact hc
end _root_.GlobalTheory.HatNF
end GlobalTheory.HatNF
