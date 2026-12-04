-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.stepA_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:08:51.918959+00:00
-- url     : https://prove2.me/submissions/8490e0dd-0a58-4b1e-8c4a-b83723467f2c

import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_88.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepA
import Theorems.hex_3b.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_inv_w1_mul_mulVec_of_inWb
import Theorems.hex_4c.hex_fb.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_NL_smulC
import Theorems.hex_9a.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_NL_left
import Theorems.hex_9e.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_NL_re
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
import Theorems.hex_f7.hex_ba.Thm_Formalism_FourierDecayAlt_P5_tL_smulC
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
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_34.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_capelli_key_first_term
import Theorems.hex_b4.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_capelli_key_second_identity
import Theorems.hex_b9.hex_88.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_quantum_minor_point_evaluation
import Theorems.hex_26.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_br1
import Theorems.hex_88.hex_36.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_br2
import Theorems.hex_37.hex_21.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_cell_preimage_mem_domain
import Theorems.hex_3d.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutMP_residue_top_holds
import Theorems.hex_2b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_fvec_last
import Theorems.hex_f3.hex_c2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_fvec_last
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_c3.hex_d6.Thm_Formalism_FourierDecayAlt_P_Qx6_diff_gamma
import Theorems.hex_78.hex_6f.Thm_Formalism_FourierDecayAlt_P_Qx6_dom_Dcell
import Theorems.hex_b7.hex_b5.Thm_Formalism_FourierDecayAlt_P_Qx6_fam_QL
import Theorems.hex_36.hex_b4.Thm_Formalism_FourierDecayAlt_P_Qx6_fam_diff
import Theorems.hex_b3.hex_f4.Thm_Formalism_FourierDecayAlt_P_Qx6_ind_resG
import Theorems.hex_a6.hex_01.Thm_Formalism_FourierDecayAlt_P_Qx6_near_pt
import Theorems.hex_c8.hex_fd.Thm_Formalism_FourierDecayAlt_P_Qx6_opL_dir
import Theorems.hex_0d.hex_fa.Thm_Formalism_FourierDecayAlt_P_Qx6_open_Dcell
import Theorems.hex_dd.hex_eb.Thm_Formalism_FourierDecayAlt_P_Qx6_open_slice
import Theorems.hex_aa.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx6_pOp_gamma
import Theorems.hex_0c.hex_b3.Thm_Formalism_FourierDecayAlt_P_Qx6_pOp_smul
import Theorems.hex_f6.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_pt_mem
import Theorems.hex_5b.hex_61.Thm_Formalism_FourierDecayAlt_P_Qx6_resG_succ
import Theorems.hex_ce.hex_d9.Thm_Formalism_FourierDecayAlt_P_Qx6_restricted_function_on_level
import Theorems.hex_d5.hex_95.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_apply
import Theorems.hex_3b.hex_37.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aCi
import Theorems.hex_de.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aY
import Theorems.hex_30.hex_9a.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_diff
import Theorems.hex_d6.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_crd
import Theorems.hex_66.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_hat_apply
import Theorems.hex_85.hex_e1.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_Mdim
import Theorems.hex_2d.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_ev_mul
import Theorems.hex_ef.hex_fa.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_tB_apply
import Theorems.hex_a6.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_uC
import Theorems.hex_19.hex_80.Thm_Formalism_FourierDecayAlt_P_Qx6_wCell_congr
import Theorems.hex_c1.hex_f7.Thm_Formalism_FourierDecayAlt_P_Qx6_wCell_succ
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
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
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_e1.hex_f7.Thm_Formalism_FourierDecayAlt_P_generator_action_preserved
import Theorems.hex_2e.hex_71.Thm_Formalism_FourierDecayAlt_P_generator_gl_level
import Theorems.hex_98.hex_eb.Thm_Formalism_FourierDecayAlt_P_left_action_rule
import Theorems.hex_c2.hex_40.Thm_Formalism_FourierDecayAlt_P_operator_preserves_fusion_forms
import Theorems.hex_6a.hex_c4.Thm_Formalism_FourierDecayAlt_P_quantum_minor_left_hermitian
import Theorems.hex_38.hex_02.Thm_Formalism_FourierDecayAlt_P_restriction_good_family
import Theorems.hex_dc.hex_b3.Thm_Formalism_FourierDecayAlt_P_restriction_mem
import Theorems.hex_ce.hex_e1.Thm_Formalism_FourierDecayAlt_P_right_action_rule
import Theorems.hex_79.hex_f0.Thm_Formalism_FourierDecayAlt_P_torus_action_rule
import Theorems.hex_b3.hex_18.Thm_Formalism_FourierDecayAlt_P_weyl_level_element_properties
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_48.hex_87.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_fvec_last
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
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
theorem _root_.solution (Wp Wq : Type) [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq]
    [NormedSpace ℂ Wq] (z z' : Fin (2 * (r + 1) + k + 1) → ℂ) (π : Mx k (r + 1) → (Wp →L[ℂ] Wp))
    (π' : Mx k (r + 1) → (Wq →L[ℂ] Wq)) (D : Set (Mx k (r + 1))) (Y : ℂ) (hz : inWb k (r + 1) z)
    (hz' : inWb k (r + 1) z') (hD : IsDom k (r + 1) z z' 0 D) (J : Mx k (r + 1) → (Wq →L[ℂ] Wp))
    (hJ : J ∈ FFl k (r + 1) z z' π π' 0 D) (c : Fin (r + 1) → ℂ) (hc : c ∈ OmX (r + 1)) (g : Mx k (r + 1))
    (hg : g ∈ Glev k (r + 1) (Fin.last r).succ) (hcg : wCell k (r + 1) (Fin.last r).succ c * g ∈ D) :
    FN k (r + 1) z z' Y J (Fin.last r).castSucc c g =
      (Y • FN k (r + 1) z z' Y J (Fin.last r).succ + Q.crd (pOp (Fin.last r)) (FN k (r + 1) z z' Y J (Fin.last r).succ) -
        Q.crd (ciOp (Fin.last r)) (Q.QL k (r + 1) z z' (Fin.last r).succ Y 1 1
          (Q.resG k (r + 1) (Fin.last r).succ J))) c g := by
  set l : Fin (r + 1) := Fin.last r with hl
  obtain ⟨hΦ, hD'⟩ := TemperedBoundGL3.br1 (π := π) (π' := π') hz hz' hD hJ hc l
  have hgD : g ∈ Dc1 l (Dcell D l.castSucc c) c := TemperedBoundGL3.cell_preimage_mem_domain l hcg
  obtain ⟨hs, hle, hri, -⟩ := hΦ
  let R : Rules := ⟨Formalism.FourierDecayAlt.P.generator_gl_level, Formalism.FourierDecayAlt.P.generator_action_preserved, Formalism.FourierDecayAlt.P.quantum_minor_left_hermitian,
    Formalism.FourierDecayAlt.P.right_action_rule, Formalism.FourierDecayAlt.P.left_action_rule, Formalism.FourierDecayAlt.P.torus_action_rule,
    Formalism.FourierDecayAlt.P.weyl_level_element_properties⟩
  set Φ := resG k (r + 1) l.castSucc J c with hΦdef
  set γ : (Fin (r + 1) → ℂ) → ℂ := fun c' => ((‖c' l‖ ^ (Mdim k (r + 1) l - 1) : ℝ) : ℂ) with hγ
  set WorkedExample : (Fin (r + 1) → ℂ) → (Wq →L[ℂ] Wp) := fun c' =>
    ((tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 0 (rho (Wq →L[ℂ] Wp) R.w l hD'.1 (J0 hD'.1 hs)) : (sfData (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1)).V) : Fn k (r + 1) (Wq →L[ℂ] Wp)) c' g
    with hF10
  set LargeParameterEstimates : (Fin (r + 1) → ℂ) → (Wq →L[ℂ] Wp) := fun c' =>
    ((tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 1 (rho (Wq →L[ℂ] Wp) R.w l hD'.1 (J0 hD'.1 hs)) : (sfData (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1)).V) : Fn k (r + 1) (Wq →L[ℂ] Wp)) c' g
    with hF11

  have hloc : ∀ (a b : Fin 2) (c' : Fin (r + 1) → ℂ), c' ∈ OmX (r + 1) → g ∈ Dc1 l (Dcell D l.castSucc c) c' →
      ((tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y a b (rho (Wq →L[ℂ] Wp) R.w l hD'.1 (J0 hD'.1 hs)) : (sfData (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1)).V) :
        Fn k (r + 1) (Wq →L[ℂ] Wp)) c' g = tL k (r + 1) z z' l.succ Y a b (fun x => Φ (w1 k (r + 1) l (c' l) * x)) g := by
    intro a b c' hc' hgD'
    rw [stp_tB_apply (ho1 l hD'.1) z z' Y a b _ hc' hg hgD']
    refine (Formalism.FourierDecayAlt.P.Qx2.ll_tL (open_slice (ho1 l hD'.1) hc') z z' Y a b).loc _ _ (fun x hx => ?_) g ⟨hg, hgD'⟩
    rw [rho_apply R.w l hD'.1 _ hc' hx.1 hx.2, restricted_function_on_level hD'.1 hs (pt_mem R.w l hc' hx.1 hx.2)]
  have hline : ∀ c'' ∈ OmX (r + 1), (∀ a : Fin (r + 1), a.val < l.val → c'' a = c a) →
      g ∈ Dc1 l (Dcell D l.castSucc c) c'' →
      FN k (r + 1) z z' Y J l.succ c'' g = -(γ c'' • WorkedExample c'') ∧
        Q.QL k (r + 1) z z' l.succ Y 1 1 (Q.resG k (r + 1) l.succ J) c'' g = γ c'' • LargeParameterEstimates c'' := by
    intro c'' hc'' hag hgD''
    have hW : wCell k (r + 1) l.castSucc c'' = wCell k (r + 1) l.castSucc c := wCell_congr (fun a ha => hag a ha)
    have hcg'' : wCell k (r + 1) l.succ c'' * g ∈ D := by
      have : wCell k (r + 1) l.castSucc c * (w1 k (r + 1) l (c'' l) * g) ∈ D := hgD''
      rw [wCell_succ, hW, Matrix.mul_assoc]
      exact this
    have hres : Q.resG k (r + 1) l.succ J c'' = γ c'' • (fun x => Φ (w1 k (r + 1) l (c'' l) * x)) := by
      funext x
      rw [resG_succ]
      simp only [Res, Pi.smul_apply]
      rw [ind_resG l.castSucc J c'' hc'' c hc (fun a ha => hag a ha)]
    have hT := residue_top_holds Wp Wq k (r + 1) z z' π π' D Y hz hz' hD J hJ c'' hc'' g hg hcg''
    refine ⟨?_, ?_⟩
    · show FN k (r + 1) z z' Y J (Fin.last (r + 1)) c'' g = _
      rw [hT]
      show -(tL k (r + 1) z z' l.succ Y 1 0 (Q.resG k (r + 1) l.succ J c'') g) = _
      rw [hres, Formalism.FourierDecayAlt.P5.tL_smulC z z' l.succ Y 1 0, Pi.smul_apply]
      simp only [hF10]
      rw [hloc 1 0 c'' hc'' hgD'']
    · show tL k (r + 1) z z' l.succ Y 1 1 (Q.resG k (r + 1) l.succ J c'') g = _
      rw [hres, Formalism.FourierDecayAlt.P5.tL_smulC z z' l.succ Y 1 1, Pi.smul_apply]
      simp only [hF11]
      rw [hloc 1 1 c'' hc'' hgD'']
  obtain ⟨hv10, hv11⟩ := hline c hc (fun _ _ => rfl) hgD

  have eL : FN k (r + 1) z z' Y J l.castSucc c g =
      γ c • NL k (r + 1) z z' l.castSucc (uC k (r + 1) l.castSucc Y) Φ (w1 k (r + 1) l (c l) * g) :=
    TemperedBoundGL3.br2 l (NL k (r + 1) z z' l.castSucc (uC k (r + 1) l.castSucc Y)) (NL_smulC z z' _ _) c
      (NL_left z z' hz _ _ _ hc) J g
  have eN : NL k (r + 1) z z' l.castSucc (uC k (r + 1) l.castSucc Y) Φ (w1 k (r + 1) l (c l) * g) =
      evP (ho1 l hD'.1) (rho (Wq →L[ℂ] Wp) R.w l hD'.1 (J0 hD'.1 hs)) c g
        (-(bTee (Wq →L[ℂ] Wp) l hD'.1 (uC k (r + 1) l.castSucc Y) * tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 0) -
          mulB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) (aCi k l) * tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 1) := by
    rw [← capelli_key_first_term hD'.1 z z' Y, ← capelli_key_second_identity hD'.1 z z' Y, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← smul_sub, ← mul_sub]
    rw [NL_re, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, stp_ev_mul (ho1 l hD'.1) (sf_aY z t) _ hc hg hgD, smul_smul, inv_w1_mul_mulVec_of_inWb l (hc l) hz g,
      quantum_minor_point_evaluation R hz hz' hD' hs hle hri (skip1 s) (skip1 t) _ hc hg hgD]
    congr 1
    simp only [aY, yv]
    rw [show fvec k (r + 1) z (Fin.last r).succ = z from Formalism.FourierDecayAlt.P.Qx5.fvec_last k (r + 1) z]
  have e1 : evP (ho1 l hD'.1) (rho (Wq →L[ℂ] Wp) R.w l hD'.1 (J0 hD'.1 hs)) c g
      (opB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) l 0 * tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 0) = pOp l WorkedExample c := by
    show ((opB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) l 0 (tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 0
      (rho (Wq →L[ℂ] Wp) R.w l hD'.1 (J0 hD'.1 hs))) : (sfData (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1)).V) :
        Fn k (r + 1) (Wq →L[ℂ] Wp)) c g = _
    unfold opB
    rw [sf_hat_apply _ (sf_good_crd _ l 0) _ hc hg hgD]
    rfl
  have eE : evP (ho1 l hD'.1) (rho (Wq →L[ℂ] Wp) R.w l hD'.1 (J0 hD'.1 hs)) c g
        (-(bTee (Wq →L[ℂ] Wp) l hD'.1 (uC k (r + 1) l.castSucc Y) * tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 0) -
          mulB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) (aCi k l) * tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 1) =
      -(uC k (r + 1) l.castSucc Y • WorkedExample c + pOp l WorkedExample c) - (c l)⁻¹ • LargeParameterEstimates c := by
    rw [map_sub, map_neg, stp_ev_mul (ho1 l hD'.1) (sf_aCi l) _ hc hg hgD]
    unfold bTee
    rw [add_mul, map_add, smul_mul_assoc, one_mul, map_smul, e1]
    rfl

  have hnear := near_pt (ho1 l hD'.1) hc hgD
  have htend : Tendsto (fun s : ℂ => Function.update c l s) (𝓝 (c l)) (𝓝 c) := by
    have h := ((continuous_const (y := c)).update l continuous_id).tendsto (c l)
    simpa using h
  have hev : ∀ᶠ s in 𝓝 (c l), FN k (r + 1) z z' Y J l.succ (Function.update c l s) g =
      (-1 : ℂ) • (γ (Function.update c l s) • WorkedExample (Function.update c l s)) := by
    filter_upwards [htend.eventually hnear] with s hs
    rw [(hline _ hs.1 (fun a ha => Function.update_of_ne (fun h => by rw [h] at ha; exact lt_irrefl _ ha) s c)
      hs.2).1, neg_one_smul]
  have hd1 : DifferentiableAt ℝ (fun c' => FN k (r + 1) z z' Y J l.succ c' g) c := by
    have hfam := fam_QL (π := π) (π' := π') Formalism.FourierDecayAlt.P.operator_preserves_fusion_forms hz hz'
      (dom_Dcell Formalism.FourierDecayAlt.P.restriction_mem hz hz' hD l.succ) Y 1 0
      (Formalism.FourierDecayAlt.P.restriction_good_family Wp Wq k (r + 1) z z' π π' D hz hz' hD J hJ l.succ)
    refine ((fam_diff hfam hc hg hcg).neg).congr_of_eventuallyEq ?_
    filter_upwards [near_pt (open_Dcell hD.1 l.succ) hc hcg] with c' hc'
    exact residue_top_holds Wp Wq k (r + 1) z z' π π' D Y hz hz' hD J hJ c' hc'.1 g hg hc'.2
  have hd2F : DifferentiableAt ℝ WorkedExample c := sf_diff (tB (Wq →L[ℂ] Wp) l.succ (ho1 l hD'.1) z z' Y 1 0
    (rho (Wq →L[ℂ] Wp) R.w l hD'.1 (J0 hD'.1 hs))).2.1 hc hg hgD
  have hd2 : DifferentiableAt ℝ (fun c' => γ c' • WorkedExample c') c := (diff_gamma l _ hc).smul hd2F
  have hp : pOp l (fun c' => FN k (r + 1) z z' Y J l.succ c' g) c =
      (-1 : ℂ) • pOp l (fun c' => γ c' • WorkedExample c') c := opL_dir l 0 (-1) hd1 hd2 hev
  have hp2 : pOp l (fun c' => γ c' • WorkedExample c') c = γ c • pOp l WorkedExample c + pOp l γ c • WorkedExample c :=
    pOp_smul l hc (diff_gamma l _ hc) hd2F
  have hp3 : pOp l γ c = (((Mdim k (r + 1) l - 1 : ℕ) : ℂ) / 2) * γ c := pOp_gamma l hc _

  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Q.crd, ciOp]
  rw [eL, eN, eE, hv10, hv11, hp, hp2, hp3, stp_uC l Y, stp_Mdim l]
  module
end Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
