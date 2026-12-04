-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PTieH.lev_ind_her
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:49:59.455355+00:00
-- url     : https://prove2.me/submissions/55b029de-07d5-421f-9538-1f531a8e0cf4

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
import Theorems.hex_6d.hex_40.Thm_Formalism_FourierDecayAlt_P_PTieH_mem_of_gen
import Theorems.hex_de.hex_12.Thm_Formalism_FourierDecayAlt_P_PTieH_waveC_closed
import Theorems.hex_9e.hex_ac.Thm_Formalism_FourierDecayAlt_P_PTieH_waveZ_closed
import Theorems.hex_a5.hex_a1.Thm_Formalism_FourierDecayAlt_P_PTieH_arel_Vw
import Theorems.hex_76.hex_42.Thm_Formalism_FourierDecayAlt_P_PTieH_zeta_step
import Theorems.hex_1f.hex_aa.Thm_Formalism_FourierDecayAlt_P_PTieH_wordOK_tr
import Theorems.hex_70.hex_53.Thm_Formalism_FourierDecayAlt_P_PTieH_mulC_tr
import Theorems.hex_3f.hex_70.Thm_Formalism_FourierDecayAlt_P_PTieH_mulZ_tr
import Theorems.hex_57.hex_6d.Thm_Formalism_FourierDecayAlt_P_PTieH_resG_smul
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
import Theorems.hex_04.hex_db.Thm_Formalism_FourierDecayAlt_P5_waveCExists
import Theorems.hex_1f.hex_6d.Thm_Formalism_FourierDecayAlt_P5_waveZExists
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
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_f9.hex_22.Thm_Formalism_FourierDecayAlt_P_JCTx5_isPlace_lev
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_37.hex_69.Thm_Formalism_FourierDecayAlt_P_PBH_glev_last_eq
import Theorems.hex_54.hex_70.Thm_Formalism_FourierDecayAlt_P_PBH_levTower_bs_z_eq_castV_liftVec
import Theorems.hex_4e.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBH_lift_lift_M
import Theorems.hex_44.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBH_rel_mk
import Theorems.hex_1f.hex_0f.Thm_Formalism_FourierDecayAlt_P_PTieB_arel_bT
import Theorems.hex_39.hex_03.Thm_Formalism_FourierDecayAlt_P_PTieB_mrel_comp
import Theorems.hex_b4.hex_7b.Thm_Formalism_FourierDecayAlt_P_PTieB_rel_comp
import Theorems.hex_28.hex_21.Thm_Formalism_FourierDecayAlt_P_PTieL_castM_iota0
import Theorems.hex_43.hex_d0.Thm_Formalism_FourierDecayAlt_P_PTieL_glue_step
import Theorems.hex_94.hex_4d.Thm_Formalism_FourierDecayAlt_P_PTieL_mrel_id
import Theorems.hex_8f.hex_63.Thm_Formalism_FourierDecayAlt_P_PTieL_pairAt_smul
import Theorems.hex_a2.hex_dd.Thm_Formalism_FourierDecayAlt_P_PTieL_rel_id
import Theorems.hex_cf.hex_78.Thm_Formalism_FourierDecayAlt_P_PTieL_step_cast
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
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
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_da.hex_c0.Thm_Formalism_FourierDecayAlt_P_actual_operators_exist
import Theorems.hex_4c.hex_35.Thm_Formalism_FourierDecayAlt_P_exists_zeta_normalized_haar
import Theorems.hex_ae.hex_68.Thm_Formalism_FourierDecayAlt_P_haar_measure_unique_up_to_scalar
import Theorems.hex_b6.hex_49.Thm_Formalism_FourierDecayAlt_P_level_start_actual
import Theorems.hex_81.hex_9c.Thm_Formalism_FourierDecayAlt_P_opposite_weyl_subgroup_closed
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_95.hex_53.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_levTower_bs_z__eq_castV_liftVec_9e54552ddca7
import Theorems.hex_60.hex_f9.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_tower___52cdab05bb0d
import Theorems.hex_07.hex_de.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_tower____5a48bb0890f9
import Theorems.hex_12.hex_90.Thm_P2M_Formalism_FourierDecayAlt_P_PTieL_glue_zero__67bb9cf19695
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
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
set_option maxHeartbeats 4000000
namespace Formalism.FourierDecayAlt.P.PTieH
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par)
    (T : D.LevTower P.k P.r Wp Wq) (hT : D.TowerNormalised T) (hP : IsPlace P T.base.z T.base.z' T.base.π T.base.π')
    (X : ActualOps P.k P.r T.base.z T.base.z' T.base.π T.base.π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π')) P.r)
    (st : Fr.Start (Pr (RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π'))) (l0 : ℕ)
    (hD : P5.IsData P T.base.z T.base.z' T.base.π T.base.π' X μ L st l0) (hl1 : 1 ≤ l0) (hl2 : l0 ≤ P.k)
    (Bs : B.RealPlaceData P.k P.r Wp Wq) (κ0 : ℂ) (hκ0 : ∀ F, B.JF Bs F = κ0 • B.JF T.base F)
    (hS : PTie.SliceStepHer) (c : Fin P.r → ℂ) :
    ∀ (j : ℕ) (hj : j ≤ P.r), (∀ l : Fin P.r, l.val < j → c l ≠ 0) →
    ∃ (Xj : ActualOps (JC.parLev P j).k (JC.parLev P j).r (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')
      (μj : Measure (Mt P.k (P.r - j)))
      (Lj : R.LevelData (Pr (RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')) (P.r - j))
      (stj : Fr.Start (Pr (RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π')))
      (Tj : RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π' →ₗ[ℂ]
        RadSp P.k (P.r - j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π'),
      P5.IsData (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' Xj μj Lj stj l0 ∧
      KB.ZetaNorm (T.bs j) μj ∧
      (∀ Φ c'' g, (Tj Φ : Fn P.k (P.r - j) (Wq →L[ℂ] Wp)) c'' g =
        (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) (P5.glue ⟨j, by omega⟩ c (PTie.shiftCf ⟨j, by omega⟩ c''))
          (D.castM (by omega) (ιLev P.k j (P.r - j) g))) ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ Φ Ψ c'', P5.pairAt μj (Tj Φ) (Tj Ψ) c'' =
        (κ : ℂ) * P5.pairAt μ Φ Ψ (P5.glue ⟨j, by omega⟩ c (PTie.shiftCf ⟨j, by omega⟩ c''))) ∧
      (∀ l : Fin (P.r - j), Rel Tj (L.p ⟨l.val + j, by omega⟩) (Lj.p l) ∧
        Rel Tj (L.c ⟨l.val + j, by omega⟩) (Lj.c l) ∧ Rel Tj (L.ci ⟨l.val + j, by omega⟩) (Lj.ci l)) ∧
      (∀ (n : ℕ) (hn : n + j ≤ P.r) (Y : ℂ),
        MRel Tj (P5.QQi L st ⟨n + j, by omega⟩ Y) (P5.QQi Lj stj ⟨n, by omega⟩ Y)) ∧
      (∀ g, P5.zeta P.k P.r T.base.z T.base.z' (D.castM (by omega) (ιLev P.k j (P.r - j) g)) =
        P5.zeta P.k (P.r - j) (T.bs j).z (T.bs j).z' g) ∧
      ∀ (S : Type) [Fintype S] [DecidableEq S],
        ∀ Φ ∈ herKc S P T.base.z T.base.z' T.base.π T.base.π' L st l0 Bs ⟨j, by omega⟩,
          Tj Φ ∈ herKc S (JC.parLev P j) (T.bs j).z (T.bs j).z' (T.bs j).π (T.bs j).π' Lj stj l0 (T.bs j) 0
  | 0, _, _ => by
    obtain ⟨μ0, hμ0⟩ := Formalism.FourierDecayAlt.P.exists_zeta_normalized_haar P.k (P.r - 0) Wp Wq (T.bs 0)
    have h1 : B.IsHaarOn (Glev P.k P.r (Fin.last P.r)) μ := hD.2.1
    obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, μ = a • μ0 := by
      have hU := Formalism.FourierDecayAlt.P.opposite_weyl_subgroup_closed P.k P.r
      have h1' := h1
      have h0 : B.IsHaarOn (Glev P.k P.r (Fin.last P.r)) μ0 := hμ0.1
      rw [glev_last_eq] at h1' h0
      exact Formalism.FourierDecayAlt.P.haar_measure_unique_up_to_scalar P.k P.r _ μ0 μ hU h0 h1'.conc h1'.left h1'.finite_compact
    have ha0 : (a : ℝ) ≠ 0 := by
      intro h
      apply h1.ne_zero
      rw [ha, show a = 0 from by exact_mod_cast h, zero_smul]
    have hD0 : P5.IsData (JC.parLev P 0) (T.bs 0).z (T.bs 0).z' (T.bs 0).π (T.bs 0).π' X μ0 L st l0 :=
      ⟨JCTx5.isPlace_lev P T ⟨0, by omega⟩ hP, hμ0.1, hD.2.2⟩
    refine ⟨X, μ0, L, st, LinearMap.id, hD0, hμ0,
      fun Φ c'' g => ?_, ⟨(a : ℝ)⁻¹, inv_pos.2 (lt_of_le_of_ne a.2 (Ne.symm ha0)), fun Φ Ψ c'' => ?_⟩,
      fun l => ⟨rel_id _, rel_id _, rel_id _⟩, fun n hn Y => mrel_id _, fun g => ?_, fun S _ _ => ?_⟩
    · rw [glue_zero', castM_iota0]; rfl
    · rw [glue_zero', ha, pairAt_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha0, Complex.ofReal_one,
        one_mul]
      rfl
    · rw [castM_iota0]
      try rfl
    · refine mem_of_gen (S := S) LinearMap.id
        (herKc S (JC.parLev P 0) (T.bs 0).z (T.bs 0).z' (T.bs 0).π (T.bs 0).π' L st l0 (T.bs 0) 0) fun Φ hΦ => ?_
      suffices H : ∀ (i : Fin (P.r + 1)) (Φ : RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π'),
          HerGenC S P T.base.z T.base.z' T.base.π T.base.π' L st l0 Bs i Φ → i.val = 0 →
          Φ ∈ herKc S (JC.parLev P 0) (T.bs 0).z (T.bs 0).z' (T.bs 0).π (T.bs 0).π' L st l0 (T.bs 0) 0 from
        H _ Φ hΦ rfl
      intro i Φ h
      induction h with
      | jf F Φ hF hΦ =>
        intro _
        by_cases hκ : κ0 = 0
        · have e : Φ = 0 := by
            apply Subtype.ext
            funext c' g
            by_cases hx : (c', g) ∈ DomR P.k P.r T.base.z T.base.z'
            · have h2 := hΦ (c', g) hx
              simp only at h2
              rw [h2, hκ0 F, resG_smul, hκ, zero_smul]
              try rfl
            · exact Φ.2.1 (c', g) hx
          rw [e]
          exact Submodule.zero_mem _
        · obtain ⟨Φ', hΦ'e⟩ : ∃ Φ' : RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π', Φ' = κ0⁻¹ • Φ := ⟨_, rfl⟩
          have hΦ' : IsRadJF (JC.parLev P 0) (T.bs 0).z (T.bs 0).z' (T.bs 0).π (T.bs 0).π' (T.bs 0) F Φ' := by
            intro x hx
            rw [hΦ'e]
            show κ0⁻¹ • (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 = _
            rw [hΦ x hx, hκ0 F, resG_smul, smul_smul, inv_mul_cancel₀ hκ, one_smul]
            try rfl
          have e : Φ = κ0 • Φ' := by rw [hΦ'e, smul_smul, mul_inv_cancel₀ hκ, one_smul]
          have hg := Submodule.subset_span (R := ℂ) (HerGenC.jf (S := S) (P := JC.parLev P 0) (z := (T.bs 0).z)
            (z' := (T.bs 0).z') (π := (T.bs 0).π) (π' := (T.bs 0).π') (L := L) (st := st) (l0 := l0) (D := T.bs 0)
            F Φ' hF hΦ')
          rw [e]
          exact Submodule.smul_mem _ κ0 hg
      | slice l w a b Φ hw hΦ ih =>
        intro he
        simp at he
      | waveC l w s Wv Wv' a b Φ hw hW hW' hΦ ih =>
        intro he
        exact waveC_closed l (by simpa using he) (wordOK_tr hD hD0 hw) hW hW' a b Φ (ih he)
      | waveZ w s Wv Wv' a b Φ hw hW hW' hΦ ih =>
        intro he
        exact waveZ_closed (by simpa [JC.parLev] using he) (wordOK_tr hD hD0 hw) hW hW' a b Φ (ih he)
  | j + 1, hj, hc => by
    obtain ⟨Xj, μj, Lj, stj, Tj, hDj, hZj, hform, ⟨κ, hκ, hpair⟩, hsite, hqq, hzeta, hher⟩ :=
      solution P T hT hP X μ L st l0 hD hl1 hl2 Bs κ0 hκ0 hS c j (by omega) (fun l hl => hc l (by omega))
    have hj' : j + 1 ≤ P.r := hj
    have hPl := JCTx5.isPlace_lev P T ⟨j + 1, by omega⟩ hP
    obtain ⟨Xs⟩ := Formalism.FourierDecayAlt.P.actual_operators_exist _ _ _ _ _ _ _ hPl
    obtain ⟨Ls, sts, h1, h2, h3, h4, h5, h6⟩ := Formalism.FourierDecayAlt.P.level_start_actual _ _ _ _ _ _ _ hPl Xs l0
    obtain ⟨μs, hμs⟩ := Formalism.FourierDecayAlt.P.exists_zeta_normalized_haar P.k (P.r - (j + 1)) Wp Wq (T.bs (j + 1))
    have hDs : P5.IsData (JC.parLev P (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z' (T.bs (j + 1)).π
        (T.bs (j + 1)).π' Xs μs Ls sts l0 := ⟨hPl, hμs.1, h1, h2, h3, h4, h5, h6⟩
    have hn : P.r - j = 1 + (P.r - (j + 1)) := by omega
    have hcj : c ⟨j, by omega⟩ ≠ 0 := hc ⟨j, by omega⟩ (by simp)
    obtain ⟨T', hf', hs', hq', hp'⟩ := step_cast (k := P.k) (n := P.r - j) (ρ := P.r - (j + 1)) hn
      (levTower_bs_z_eq_castV_liftVec T j hj') (levTower_bs_z'_eq_castV_liftVec T j hj') (T.bs (j + 1)).z_mem (T.bs (j + 1)).z'_mem (tower_π T j hj')
      (tower_π' T j hj') Xj Xs Lj stj Ls sts (M.sgn (JC.parLev P j) l0) μj μs hDj.2.2.1 hDs.2.2.1
      hDj.2.2.2.1 hDs.2.2.2.1 hZj.1 hμs.1 hZj.2 hμs.2 (c ⟨j, by omega⟩) hcj
    have hform1 : ∀ Φ c'' g, ((T' ∘ₗ Tj) Φ : Fn P.k (P.r - (j + 1)) (Wq →L[ℂ] Wp)) c'' g =
        (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) (P5.glue ⟨j + 1, by omega⟩ c (PTie.shiftCf ⟨j + 1, by omega⟩ c''))
          (D.castM (by omega) (ιLev P.k (j + 1) (P.r - (j + 1)) g)) := by
      intro Φ c'' g
      rw [LinearMap.comp_apply, hf', hform, glue_step j hj' c c'' hn,
        lift_lift_M j (P.r - (j + 1)) (P.r - j) P.r hn.symm (by omega) (by omega)]
    have hzeta1 : ∀ g, P5.zeta P.k P.r T.base.z T.base.z' (D.castM (by omega) (ιLev P.k (j + 1) (P.r - (j + 1)) g)) =
        P5.zeta P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z' g := by
      intro g
      rw [← lift_lift_M j (P.r - (j + 1)) (P.r - j) P.r hn.symm (by omega) (by omega), hzeta,
        zeta_step hn (levTower_bs_z_eq_castV_liftVec T j hj') (levTower_bs_z'_eq_castV_liftVec T j hj') g]
    refine ⟨Xs, μs, Ls, sts, T' ∘ₗ Tj, hDs, hμs, hform1, ⟨κ, hκ, fun Φ Ψ c'' => ?_⟩,
      fun l => ?_, fun n hn' Y => ?_, hzeta1, fun S _ _ => ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hp', hpair, glue_step j hj' c c'' hn]
    · have e : (⟨l.val + 1 + j, by omega⟩ : Fin P.r) = ⟨l.val + (j + 1), by omega⟩ :=
        Fin.ext (show l.val + 1 + j = l.val + (j + 1) by omega)
      obtain ⟨a1, a2, a3⟩ := hsite ⟨l.val + 1, by omega⟩
      obtain ⟨b1, b2, b3⟩ := hs' l
      rw [← e]
      exact ⟨rel_comp a1 b1, rel_comp a2 b2, rel_comp a3 b3⟩
    · have e : (⟨n + 1 + j, by omega⟩ : Fin (P.r + 1)) = ⟨n + (j + 1), by omega⟩ :=
        Fin.ext (show n + 1 + j = n + (j + 1) by omega)
      have a := hqq (n + 1) (by omega) Y
      have b := hq' n (by omega) Y
      rw [← e]
      exact mrel_comp a b
    · refine mem_of_gen (S := S) (T' ∘ₗ Tj) (herKc S (JC.parLev P (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z'
        (T.bs (j + 1)).π (T.bs (j + 1)).π' Ls sts l0 (T.bs (j + 1)) 0) fun Φ hΦ => ?_
      suffices H : ∀ (i : Fin (P.r + 1)) (Φ : RadSp P.k P.r T.base.z T.base.z' T.base.π T.base.π'),
          HerGenC S P T.base.z T.base.z' T.base.π T.base.π' L st l0 Bs i Φ → i.val = j + 1 →
          (T' ∘ₗ Tj) Φ ∈ herKc S (JC.parLev P (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z' (T.bs (j + 1)).π
            (T.bs (j + 1)).π' Ls sts l0 (T.bs (j + 1)) 0 from H _ Φ hΦ rfl
      intro i Φ h
      induction h with
      | jf F Φ hF hΦ =>
        intro he
        simp at he
      | slice l w a b Φ hw hΦ ih =>
        intro he
        have hl : l.val = j := by simp at he; omega
        have hmem : Φ ∈ herKc S P T.base.z T.base.z' T.base.π T.base.π' L st l0 Bs ⟨j, by omega⟩ := by
          have e : l.castSucc = ⟨j, by omega⟩ := Fin.ext (by simp [hl])
          exact Submodule.subset_span (by rw [← e]; exact hΦ)
        have hTΦ := hher S Φ hmem
        have hl' : l = ⟨0 + j, by omega⟩ := Fin.ext (by simp [hl])
        obtain ⟨a1, a2, a3⟩ := hsite ⟨0, by omega⟩
        have hrel := arel_bT (σ := P5.site L ⟨0 + j, by omega⟩) (σ' := P5.site Lj ⟨0, by omega⟩) a1 a2 a3 w a b
        have e2 : Tj ((P5.bTl L ⟨0 + j, by omega⟩ w a b).1 Φ) =
            (P5.bTl Lj (⟨0, by change 0 < P.r - j; omega⟩ : Fin (JC.parLev P j).r) w a b).1 (Tj Φ) :=
          (LinearMap.congr_fun hrel.1 Φ).symm
        rw [LinearMap.comp_apply, hl', e2]
        exact hS Wp Wq P T hP hT j hj' l0 hl1 hl2 Xj μj Lj stj Xs μs Ls sts hDj hDs T' (c ⟨j, by omega⟩) hcj hf' S w a b
          (wordOK_tr hD hDj hw) (Tj Φ) hTΦ
      | waveC l w s Wv Wv' a b Φ hw hW hW' hΦ ih =>
        intro he
        have hl : l.val = j + 1 := by simpa using he
        obtain ⟨Wl, hWl⟩ := Formalism.FourierDecayAlt.P5.waveCExists Wp Wq P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z'
          (T.bs (j + 1)).π (T.bs (j + 1)).π' ⟨0, by omega⟩ s
        obtain ⟨Wl', hWl'⟩ := Formalism.FourierDecayAlt.P5.waveCExists Wp Wq P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z'
          (T.bs (j + 1)).π (T.bs (j + 1)).π' ⟨0, by omega⟩ (-s)
        have hrel : Rel (T' ∘ₗ Tj) (mkP Wv Wv') (mkP Wl Wl') :=
          rel_mk (fun v => mulC_tr (i := j + 1) (by omega) c (T' ∘ₗ Tj) hform1 l hl s hW hWl v)
            (fun v => mulC_tr (i := j + 1) (by omega) c (T' ∘ₗ Tj) hform1 l hl (-s) hW' hWl' v)
        have hV := arel_Vw hrel s w
        have e : (T' ∘ₗ Tj) ((Wd.Vw (mkP Wv Wv') s w a b).1 Φ) = (Wd.Vw (mkP Wl Wl') s w a b).1 ((T' ∘ₗ Tj) Φ) :=
          (LinearMap.congr_fun (hV a b).1 Φ).symm
        rw [e]
        exact waveC_closed (⟨0, by have := l.isLt; change 0 < P.r - (j + 1); omega⟩ : Fin (JC.parLev P (j + 1)).r) rfl (wordOK_tr hD hDs hw) hWl hWl' a b _ (ih he)
      | waveZ w s Wv Wv' a b Φ hw hW hW' hΦ ih =>
        intro he
        have hr : P.r = j + 1 := by simpa using he
        obtain ⟨Wl, hWl⟩ := Formalism.FourierDecayAlt.P5.waveZExists Wp Wq P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z'
          (T.bs (j + 1)).π (T.bs (j + 1)).π' s
        obtain ⟨Wl', hWl'⟩ := Formalism.FourierDecayAlt.P5.waveZExists Wp Wq P.k (P.r - (j + 1)) (T.bs (j + 1)).z (T.bs (j + 1)).z'
          (T.bs (j + 1)).π (T.bs (j + 1)).π' (-s)
        have hrel : Rel (T' ∘ₗ Tj) (mkP Wv Wv') (mkP Wl Wl') :=
          rel_mk (fun v => mulZ_tr (i := j + 1) c (T' ∘ₗ Tj) hj' hform1 hzeta1 s hW hWl v)
            (fun v => mulZ_tr (i := j + 1) c (T' ∘ₗ Tj) hj' hform1 hzeta1 (-s) hW' hWl' v)
        have hV := arel_Vw hrel s w
        have e : (T' ∘ₗ Tj) ((Wd.Vw (mkP Wv Wv') s w a b).1 Φ) = (Wd.Vw (mkP Wl Wl') s w a b).1 ((T' ∘ₗ Tj) Φ) :=
          (LinearMap.congr_fun (hV a b).1 Φ).symm
        rw [e]
        exact waveZ_closed (by simp [JC.parLev]; omega) (wordOK_tr hD hDs hw) hWl hWl' a b _ (ih he)
end Formalism.FourierDecayAlt.P.PTieH
