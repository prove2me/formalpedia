-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.spectral_sobolev_second_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:05:41.838839+00:00
-- url     : https://prove2.me/submissions/ebe24ecb-829a-4ed3-8242-7b3bea5eec28

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_25.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralSobolevSecondOrder
import Theorems.hex_e4.hex_d8.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_sob1__d38fb6db6a3b
import Theorems.hex_3c.hex_db.Thm_Formalism_FourierDecayAlt_P_CutSE_path_hasDerivAt_im
import Theorems.hex_a0.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutSE_path_hasDerivAt_re
import Theorems.hex_d5.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutSE_path_cont_re
import Theorems.hex_c6.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutSE_path_cont_im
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
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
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
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_71.hex_96.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_step1
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_15.hex_f7.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_step1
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
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr
import Theorems.hex_81.hex_cb.Thm_Formalism_FourierDecayAlt_TL_PT_prod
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
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp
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
open MeasureTheory Filter Topology Set
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
private theorem sq_norm_le_of_hasDerivAt_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    {φ φ' : ℝ → E} (hd : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) (hc : ContinuousOn φ' (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ENNReal.ofReal (‖φ x‖ ^ 2) ≤
      ENNReal.ofReal (2 / (b - a)) * (∫⁻ y in Icc a b, ENNReal.ofReal (‖φ y‖ ^ 2)) +
        ENNReal.ofReal (8 * (b - a)) * ∫⁻ y in Icc a b, ENNReal.ofReal (‖φ' y‖ ^ 2) := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hi1 : IntegrableOn (fun y => ‖φ y‖ ^ 2) (Icc a b) :=
    (hφc.norm.pow 2).integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun y => ‖φ' y‖ ^ 2) (Icc a b) :=
    (hc.norm.pow 2).integrableOn_compact isCompact_Icc
  have h1 : 0 ≤ ∫ y in Icc a b, ‖φ y‖ ^ 2 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∫ y in Icc a b, ‖φ' y‖ ^ 2 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  refine (ENNReal.ofReal_le_ofReal (sob1' hab hd hc hx)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 / (b - a) by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 * (b - a) by positivity),
    ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
end Formalism.FourierDecayAlt.P.CutSE
end
end

set_option autoImplicit false
open MeasureTheory Filter Topology Set
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : JSSob2 := by
  intro t0 δ hδ
  refine ⟨(2 / δ + 8 * δ) ^ 2, ?_⟩
  intro E _ _ f fx fy fxy hf hfy hfxc hfxyc t ht
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, t = (x : ℂ) + (y : ℂ) * Complex.I :=
    ⟨t.re, t.im, (Complex.re_add_im t).symm⟩
  set D := Metric.closedBall t0 (2 * δ) with hD
  have hh0 : 0 < δ / 2 := by positivity
  have hfC : ContinuousOn f D := fun p hp => (hf p hp).continuousAt.continuousWithinAt
  have hfyC : ContinuousOn fy D := fun p hp => by
    obtain ⟨_, H⟩ := hfy p hp
    exact H.continuousAt.continuousWithinAt
  set g : ℂ → ℝ := fun p => ‖f p‖ ^ 2 + ‖fx p‖ ^ 2 + ‖fy p‖ ^ 2 + ‖fxy p‖ ^ 2 with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p => by simp only [hg]; positivity
  have hgC : ContinuousOn g D :=
    (((hfC.norm.pow 2).add (hfxc.norm.pow 2)).add (hfyC.norm.pow 2)).add (hfxyc.norm.pow 2)
  have hin : ∀ u ∈ Icc (x - δ / 2) (x + δ / 2), ∀ w ∈ Icc (y - δ / 2) (y + δ / 2),
      (u : ℂ) + (w : ℂ) * Complex.I ∈ D := by
    intro u hu w hw
    rw [hD, Metric.mem_closedBall]
    have hz : (u : ℂ) + (w : ℂ) * Complex.I - ((x : ℂ) + (y : ℂ) * Complex.I) =
        ((u - x : ℝ) : ℂ) + ((w - y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hu' : |u - x| ≤ δ / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hw' : |w - y| ≤ δ / 2 := abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have h1 : dist ((u : ℂ) + (w : ℂ) * Complex.I) ((x : ℂ) + (y : ℂ) * Complex.I) ≤ δ := by
      rw [dist_eq_norm, hz]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
        zero_add]
      linarith
    have h2 : dist ((x : ℂ) + (y : ℂ) * Complex.I) t0 < δ := ht
    linarith [dist_triangle ((u : ℂ) + (w : ℂ) * Complex.I) ((x : ℂ) + (y : ℂ) * Complex.I) t0]
  have hxA : x ∈ Icc (x - δ / 2) (x + δ / 2) := ⟨by linarith, by linarith⟩
  have hyB : y ∈ Icc (y - δ / 2) (y + δ / 2) := ⟨by linarith, by linarith⟩
  have hab : ∀ c : ℝ, c - δ / 2 < c + δ / 2 := fun c => by linarith
  have hL : ∀ c : ℝ, c + δ / 2 - (c - δ / 2) = δ := fun c => by ring
  have dIm : ∀ u w : ℝ, (u : ℂ) + (w : ℂ) * Complex.I ∈ D →
      HasDerivAt (fun s : ℝ => f ((u : ℂ) + (s : ℂ) * Complex.I)) (fy ((u : ℂ) + (w : ℂ) * Complex.I)) w := by
    intro u w hp
    have := (hf _ hp).comp_hasDerivAt w (path_hasDerivAt_im u w)
    simpa [Function.comp_def] using this
  have dRe : ∀ u w : ℝ, (u : ℂ) + (w : ℂ) * Complex.I ∈ D →
      HasDerivAt (fun s : ℝ => f ((s : ℂ) + (w : ℂ) * Complex.I)) (fx ((u : ℂ) + (w : ℂ) * Complex.I)) u := by
    intro u w hp
    have := (hf _ hp).comp_hasDerivAt u (path_hasDerivAt_re u w)
    simpa [Function.comp_def] using this
  have dReY : ∀ u w : ℝ, (u : ℂ) + (w : ℂ) * Complex.I ∈ D →
      HasDerivAt (fun s : ℝ => fy ((s : ℂ) + (w : ℂ) * Complex.I)) (fxy ((u : ℂ) + (w : ℂ) * Complex.I)) u := by
    intro u w hp
    obtain ⟨_, H⟩ := hfy _ hp
    have := H.comp_hasDerivAt u (path_hasDerivAt_re u w)
    simpa [Function.comp_def] using this
  have hCeq : ENNReal.ofReal (2 / δ) + ENNReal.ofReal (8 * δ) = ENNReal.ofReal (2 / δ + 8 * δ) :=
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hC : ENNReal.ofReal (2 / δ + 8 * δ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have step2f : ∀ w ∈ Icc (y - δ / 2) (y + δ / 2),
      ENNReal.ofReal (‖f ((x : ℂ) + (w : ℂ) * Complex.I)‖ ^ 2) ≤
        ENNReal.ofReal (2 / δ + 8 * δ) *
          ∫⁻ u in Icc (x - δ / 2) (x + δ / 2), ENNReal.ofReal (g ((u : ℂ) + (w : ℂ) * Complex.I)) := by
    intro w hw
    have hs := sq_norm_le_of_hasDerivAt_on_Icc (hab x) (φ := fun s : ℝ => f ((s : ℂ) + (w : ℂ) * Complex.I))
      (φ' := fun s : ℝ => fx ((s : ℂ) + (w : ℂ) * Complex.I))
      (fun u hu => dRe u w (hin u hu w hw))
      (hfxc.comp (path_cont_re w).continuousOn fun u hu => hin u hu w hw) hxA
    rw [hL x] at hs
    refine hs.trans ?_
    rw [← hCeq, add_mul]
    refine add_le_add (mul_le_mul' le_rfl (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_))
      (mul_le_mul' le_rfl (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_))
    · simp only [hg]
      nlinarith [sq_nonneg ‖fx ((u : ℂ) + (w : ℂ) * Complex.I)‖, sq_nonneg ‖fy ((u : ℂ) + (w : ℂ) * Complex.I)‖,
        sq_nonneg ‖fxy ((u : ℂ) + (w : ℂ) * Complex.I)‖]
    · simp only [hg]
      nlinarith [sq_nonneg ‖f ((u : ℂ) + (w : ℂ) * Complex.I)‖, sq_nonneg ‖fy ((u : ℂ) + (w : ℂ) * Complex.I)‖,
        sq_nonneg ‖fxy ((u : ℂ) + (w : ℂ) * Complex.I)‖]
  have step2fy : ∀ w ∈ Icc (y - δ / 2) (y + δ / 2),
      ENNReal.ofReal (‖fy ((x : ℂ) + (w : ℂ) * Complex.I)‖ ^ 2) ≤
        ENNReal.ofReal (2 / δ + 8 * δ) *
          ∫⁻ u in Icc (x - δ / 2) (x + δ / 2), ENNReal.ofReal (g ((u : ℂ) + (w : ℂ) * Complex.I)) := by
    intro w hw
    have hs := sq_norm_le_of_hasDerivAt_on_Icc (hab x) (φ := fun s : ℝ => fy ((s : ℂ) + (w : ℂ) * Complex.I))
      (φ' := fun s : ℝ => fxy ((s : ℂ) + (w : ℂ) * Complex.I))
      (fun u hu => dReY u w (hin u hu w hw))
      (hfxyc.comp (path_cont_re w).continuousOn fun u hu => hin u hu w hw) hxA
    rw [hL x] at hs
    refine hs.trans ?_
    rw [← hCeq, add_mul]
    refine add_le_add (mul_le_mul' le_rfl (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_))
      (mul_le_mul' le_rfl (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_))
    · simp only [hg]
      nlinarith [sq_nonneg ‖fx ((u : ℂ) + (w : ℂ) * Complex.I)‖, sq_nonneg ‖f ((u : ℂ) + (w : ℂ) * Complex.I)‖,
        sq_nonneg ‖fxy ((u : ℂ) + (w : ℂ) * Complex.I)‖]
    · simp only [hg]
      nlinarith [sq_nonneg ‖f ((u : ℂ) + (w : ℂ) * Complex.I)‖, sq_nonneg ‖fy ((u : ℂ) + (w : ℂ) * Complex.I)‖,
        sq_nonneg ‖fx ((u : ℂ) + (w : ℂ) * Complex.I)‖]
  have step1 := sq_norm_le_of_hasDerivAt_on_Icc (hab y) (φ := fun s : ℝ => f ((x : ℂ) + (s : ℂ) * Complex.I))
    (φ' := fun s : ℝ => fy ((x : ℂ) + (s : ℂ) * Complex.I))
    (fun w hw => dIm x w (hin x hxA w hw))
    (hfyC.comp (path_cont_im x).continuousOn fun w hw => hin x hxA w hw) hyB
  rw [hL y] at step1
  have hJ1 := lintegral_mono_ae (μ := volume.restrict (Icc (y - δ / 2) (y + δ / 2)))
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall step2f))
  have hJ2 := lintegral_mono_ae (μ := volume.restrict (Icc (y - δ / 2) (y + δ / 2)))
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall step2fy))
  rw [lintegral_const_mul' _ _ hC] at hJ1 hJ2
  set J := ∫⁻ w in Icc (y - δ / 2) (y + δ / 2),
    ∫⁻ u in Icc (x - δ / 2) (x + δ / 2), ENNReal.ofReal (g ((u : ℂ) + (w : ℂ) * Complex.I)) with hJ
  have hmain : ENNReal.ofReal (‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) ≤
      ENNReal.ofReal (2 / δ + 8 * δ) * ENNReal.ofReal (2 / δ + 8 * δ) * J := by
    refine step1.trans ?_
    calc _ ≤ ENNReal.ofReal (2 / δ) * (ENNReal.ofReal (2 / δ + 8 * δ) * J) +
          ENNReal.ofReal (8 * δ) * (ENNReal.ofReal (2 / δ + 8 * δ) * J) :=
          add_le_add (mul_le_mul' le_rfl hJ1) (mul_le_mul' le_rfl hJ2)
      _ = ENNReal.ofReal (2 / δ + 8 * δ) * ENNReal.ofReal (2 / δ + 8 * δ) * J := by
          rw [← add_mul, hCeq, mul_assoc]
  have hJD : J ≤ ∫⁻ z in D, ENNReal.ofReal (g z) := by
    have hpc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
    have hGc : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal (g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))
        (Icc (x - δ / 2) (x + δ / 2) ×ˢ Icc (y - δ / 2) (y + δ / 2)) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (hgC.comp hpc.continuousOn fun p hp => hin p.1 hp.1 p.2 hp.2)
    have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))
        ((volume.restrict (Icc (x - δ / 2) (x + δ / 2))).prod (volume.restrict (Icc (y - δ / 2) (y + δ / 2)))) := by
      rw [Measure.prod_restrict]
      exact hGc.aemeasurable (measurableSet_Icc.prod measurableSet_Icc)
    have hfub : J = ∫⁻ p in Icc (x - δ / 2) (x + δ / 2) ×ˢ Icc (y - δ / 2) (y + δ / 2),
        ENNReal.ofReal (g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hmeas]
    have hmp := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => ENNReal.ofReal (g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))
      (Icc (x - δ / 2) (x + δ / 2) ×ˢ Icc (y - δ / 2) (y + δ / 2))
    simp only [Complex.measurableEquivRealProd_apply, Complex.re_add_im] at hmp
    rw [hfub, ← hmp]
    refine lintegral_mono_set fun z hz => ?_
    have hz' : (z.re, z.im) ∈ Icc (x - δ / 2) (x + δ / 2) ×ˢ Icc (y - δ / 2) (y + δ / 2) := by
      simpa [Complex.measurableEquivRealProd_apply] using hz
    have := hin z.re hz'.1 z.im hz'.2
    rwa [Complex.re_add_im] at this
  have hgi : IntegrableOn g D := hgC.integrableOn_compact (isCompact_closedBall _ _)
  have hG : ∫⁻ z in D, ENNReal.ofReal (g z) = ENNReal.ofReal (∫ z in D, g z) :=
    (ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall fun z => hg0 z)).symm
  have hint_nn : 0 ≤ (2 / δ + 8 * δ) ^ 2 * ∫ z in D, g z :=
    mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_closedBall fun z _ => hg0 z)
  have hfin : ENNReal.ofReal (‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) ≤
      ENNReal.ofReal ((2 / δ + 8 * δ) ^ 2 * ∫ z in D, g z) := by
    calc _ ≤ ENNReal.ofReal (2 / δ + 8 * δ) * ENNReal.ofReal (2 / δ + 8 * δ) * J := hmain
      _ ≤ ENNReal.ofReal (2 / δ + 8 * δ) * ENNReal.ofReal (2 / δ + 8 * δ) *
          ∫⁻ z in D, ENNReal.ofReal (g z) := mul_le_mul' le_rfl hJD
      _ = _ := by
        rw [hG, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 / δ + 8 * δ by positivity),
          ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ (2 / δ + 8 * δ) * (2 / δ + 8 * δ) by positivity)]
        congr 1
        ring
  exact (ENNReal.ofReal_le_ofReal_iff hint_nn).1 hfin
end Formalism.FourierDecayAlt.P.CutSE
