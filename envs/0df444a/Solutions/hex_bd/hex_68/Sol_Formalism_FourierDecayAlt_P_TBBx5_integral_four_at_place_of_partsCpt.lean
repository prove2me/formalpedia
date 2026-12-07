-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.integral_four_at_place_of_partsCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:23:05.56524+00:00
-- url     : https://prove2.me/submissions/040721b4-f6ee-4dd5-a61c-8c8b1fe1537f

import Definitions.hex_ff.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptDefs
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Theorems.hex_c6.hex_f8.Thm_Formalism_FourierDecayAlt_P_TBBx5_form_csCpt
import Theorems.hex_17.hex_82.Thm_Formalism_FourierDecayAlt_P_TBBx5_form_re_nonnegCpt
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
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_d0.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutBP_GLG_normC_pos
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_f6.hex_94.Thm_Formalism_FourierDecayAlt_P_PBL_rr_eq_form
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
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
import Theorems.hex_c9.hex_e7.Thm_Formalism_FourierDecayAlt_P_TBBx1_isExt_self
import Theorems.hex_0e.hex_66.Thm_Formalism_FourierDecayAlt_P_TBBx5_isExt_minusW
import Theorems.hex_11.hex_a7.Thm_Formalism_FourierDecayAlt_P_TBBx5_isExt_plusW
import Theorems.hex_f1.hex_15.Thm_Formalism_FourierDecayAlt_P_TBBx5_isExt_self
import Theorems.hex_34.hex_f7.Thm_Formalism_FourierDecayAlt_P_TBBx5_li_ew
import Theorems.hex_77.hex_60.Thm_Formalism_FourierDecayAlt_P_TBBx5_li_locPt
import Theorems.hex_9d.hex_7b.Thm_Formalism_FourierDecayAlt_P_TBBx5_li_np
import Theorems.hex_80.hex_1e.Thm_Formalism_FourierDecayAlt_P_TBBx5_mn_pick
import Theorems.hex_81.hex_61.Thm_Formalism_FourierDecayAlt_P_TBBx5_normC_minusW
import Theorems.hex_d7.hex_ec.Thm_Formalism_FourierDecayAlt_P_TBBx5_normC_plusW
import Theorems.hex_f1.hex_ee.Thm_Formalism_FourierDecayAlt_P_TBBx5_normC_pos
import Theorems.hex_ff.hex_bc.Thm_Formalism_FourierDecayAlt_P_TBBx5_prod_map_pos
import Theorems.hex_4e.hex_d7.Thm_Formalism_FourierDecayAlt_P_TBBx5_scal_cs
import Theorems.hex_7e.hex_55.Thm_Formalism_FourierDecayAlt_P_TBBx5_sqrt_mul_le_avg
import Theorems.hex_06.hex_69.Thm_Formalism_FourierDecayAlt_P_TBBx5_sum_le_max
import Theorems.hex_d8.hex_00.Thm_Formalism_FourierDecayAlt_P_TBBx5_ysOf_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_47.hex_20.Thm_Formalism_FourierDecayAlt_P_slice_compact_support_coefficient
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (hA : P5.ThmPActualCpt) (hSS : KB.SizeStdCpt) (hDL : KB.DegLift) (p : KB.Pl P Wp Wq)
    (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (Λ : ℝ) (K N : ℕ) (hpos : FormNonnegCpt p)
    (hF : KB.CptCoef p.T.base F) (hnn : ∀ y, 0 < nn y) (hgrid : LiftGrid p nn Y Λ K N) :
    TBB.KernelArgumentHypothesisScalar p nn F Y Λ K N := by
  intro b s hb hs hbs h hh w hw hlen t t' ht ht'
  have ha0 : D.IsLocPt (h ++ [(s, t)]) (b + s - 1) := li_locPt h b s t hb hs hh ht
  have ha0' : D.IsLocPt (h ++ [(s, t')]) (b + s - 1) := li_locPt h b s t' hb hs hh ht'
  obtain ⟨grid, hgr⟩ := hgrid b s hb hs hbs w hw hlen
  generalize hJ : b + s - 1 = j at hbs ha0 ha0' grid hgr ⊢

  have hcv : ∀ (w' : List C.Letter) (a0 : C.LPt) (h0 : D.IsLocPt a0 j),
      PBL.CV (p.T.bs j) (KB.slv p.T F j hbs w' a0 h0.2) :=
    fun w' a0 h0 e => Formalism.FourierDecayAlt.P.slice_compact_support_coefficient _ _ P p F j hbs w' a0 h0 hF e
  have hf0 : ∀ (w' : List C.Letter) (a0 : C.LPt) (h0 : D.IsLocPt a0 j), KB.CutWord P p.l0 w' →
      0 ≤ (p.form j hbs w' (KB.slv p.T F j hbs w' a0 h0.2) (KB.slv p.T F j hbs w' a0 h0.2)).re :=
    fun w' a0 h0 hw' => form_re_nonnegCpt p hpos j hbs w' hw' _ (hcv w' a0 h0)
  have hEw0 : ∀ (w' : List C.Letter) (a0 : C.LPt) (h0 : D.IsLocPt a0 j), KB.CutWord P p.l0 w' →
      0 ≤ TBB.Ew p nn F j w' a0 := by
    intro w' a0 h0 hw'
    rw [li_ew p nn F j hbs w' a0 h0]
    exact mul_nonneg (div_nonneg (mul_self_nonneg _) (normC_pos nn hnn w').le) (hf0 w' a0 h0 hw')
  have hc : 0 < TBB.normC nn w := normC_pos nn hnn w

  have key1 : ∀ (sA sA' c R fa fb : ℝ), 0 ≤ sA → 0 ≤ sA' → 0 < c → 0 ≤ fa → 0 ≤ fb → R ^ 2 ≤ fa * fb →
      sA * sA' / c * R ≤ (sA * sA / c * fa + sA' * sA' / c * fb) / 2 := by
    intro sA sA' c R fa fb h1 h2 h3 h4 h5 h6
    have hR : R ≤ Real.sqrt fa * Real.sqrt fb := by
      rw [← Real.sqrt_mul h4]
      exact (le_abs_self R).trans (Real.abs_le_sqrt h6)
    have e1 := Real.sq_sqrt h4
    have e2 := Real.sq_sqrt h5
    have h7 : sA * sA' * R ≤ (sA * sA * fa + sA' * sA' * fb) / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hR (mul_nonneg h1 h2),
        sq_nonneg (sA * Real.sqrt fa - sA' * Real.sqrt fb)]
    have e3 : sA * sA' / c * R = (sA * sA' * R) / c := by ring
    have e4 : (sA * sA / c * fa + sA' * sA' / c * fb) / 2 = ((sA * sA * fa + sA' * sA' * fb) / 2) / c := by
      ring
    rw [e3, e4]
    exact div_le_div_of_nonneg_right h7 h3.le
  have hcs := form_csCpt p hpos j hbs w hw.1 _ _ (hcv w _ ha0) (hcv w _ ha0')
  have b1 : ‖TBB.NP p nn F j w (h ++ [(s, t)]) (h ++ [(s, t')])‖ ≤
      (TBB.Ew p nn F j w (h ++ [(s, t)]) + TBB.Ew p nn F j w (h ++ [(s, t')])) / 2 := by
    rw [li_np p nn F j hbs w _ _ ha0 ha0', li_ew p nn F j hbs w _ ha0, li_ew p nn F j hbs w _ ha0',
      norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc.le)]
    exact key1 _ _ _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hc (hf0 w _ ha0 hw.1)
      (hf0 w _ ha0' hw.1) hcs

  have hnode : ∀ n : Fin K → Fin (2 * (j - s) + s + 1),
      Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) *
        Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) / TBB.normC nn w *
        ‖KB.pairJ (p.form j hbs w) (ysOf grid n)
          (KB.slv p.T F j hbs (KB.plusW (ysOf grid n) w) _ ha0.2)
          (KB.slv p.T F j hbs (KB.minusW (ysOf grid n) w) _ ha0'.2)‖ ≤
      Real.sqrt (((ysOf grid n).map nn).prod * ((ysOf grid n).map fun y => nn (y + 1)).prod /
        ((ysOf grid n).map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod) *
      Real.sqrt (TBB.Ew p nn F j (KB.plusW (ysOf grid n) w) (h ++ [(s, t)]) *
        TBB.Ew p nn F j (KB.minusW (ysOf grid n) w) (h ++ [(s, t')])) := by
    intro n
    obtain ⟨hcp, hcm, hpw⟩ := hgr.2.2.1 n
    obtain ⟨hq, hSS2⟩ := hSS hA _ _ P p j hbs w (ysOf grid n) hcp hcm hpw
    have hq0 : 0 < ((ysOf grid n).map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod := by
      apply List.prod_pos
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hq y hy
    have hP1 := prod_map_pos nn hnn (ysOf grid n)
    have hP2 := prod_map_pos (fun y => nn (y + 1)) (fun y => hnn _) (ysOf grid n)
    have hcs2 := hSS2 _ _ (hcv _ _ ha0) (hcv _ _ ha0')
    rw [li_ew p nn F j hbs _ _ ha0, li_ew p nn F j hbs _ _ ha0', normC_plusW, normC_minusW]
    have hsc := scal_cs
      (Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) *
        Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) / TBB.normC nn w)
      (Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) *
        Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) / TBB.normC nn w)
      (Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) *
        Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) / TBB.normC nn w)
      _ _ _ _ _ _
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc.le)
      (by ring)
      (div_nonneg (mul_self_nonneg _) hc.le) (div_nonneg (mul_self_nonneg _) hc.le)
      hq0 hP1 hP2 (norm_nonneg _) (hf0 _ _ ha0 hcp) (hf0 _ _ ha0' hcm) hcs2
    convert hsc using 3
    all_goals field_simp

  obtain ⟨n₀, hn₀⟩ := sum_le_max
    (fun n : Fin K → Fin (2 * (j - s) + s + 1) => |∏ a, F7.lagCo (grid a) (n a)| *
      Real.sqrt (((ysOf grid n).map nn).prod * ((ysOf grid n).map fun y => nn (y + 1)).prod /
        ((ysOf grid n).map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod))
    (fun n => Real.sqrt (TBB.Ew p nn F j (KB.plusW (ysOf grid n) w) (h ++ [(s, t)]) *
        TBB.Ew p nn F j (KB.minusW (ysOf grid n) w) (h ++ [(s, t')])))
    (Λ ^ K) (fun n => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (fun n => Real.sqrt_nonneg _)
    hgr.2.2.2
  obtain ⟨hcp₀, hcm₀, -⟩ := hgr.2.2.1 n₀
  have b2 : ‖t⁻¹ - t'⁻¹‖ ^ K * ‖TBB.NP p nn F j w (h ++ [(s, t)]) (h ++ [(s, t')])‖ ≤
      Λ ^ K * ((TBB.Ew p nn F j (KB.plusW (ysOf grid n₀) w) (h ++ [(s, t)]) +
        TBB.Ew p nn F j (KB.minusW (ysOf grid n₀) w) (h ++ [(s, t')])) / 2) := by
    have hDL' := hDL _ _ P p F j s hbs w h h t t' ha0 ha0' K grid hF hgr.1
    rw [PBL.rr_eq_form p F j hbs w _ _ ha0 ha0'] at hDL'
    have hnorm : ‖t⁻¹ - t'⁻¹‖ ^ K *
        ‖p.form j hbs w (KB.slv p.T F j hbs w _ ha0.2) (KB.slv p.T F j hbs w _ ha0'.2)‖ ≤
        ∑ n : Fin K → Fin (2 * (j - s) + s + 1), |∏ a, F7.lagCo (grid a) (n a)| *
          ‖KB.pairJ (p.form j hbs w) (ysOf grid n)
            (KB.slv p.T F j hbs (KB.plusW (ysOf grid n) w) _ ha0.2)
            (KB.slv p.T F j hbs (KB.minusW (ysOf grid n) w) _ ha0'.2)‖ := by
      have e : ‖t⁻¹ - t'⁻¹‖ ^ K *
          ‖p.form j hbs w (KB.slv p.T F j hbs w _ ha0.2) (KB.slv p.T F j hbs w _ ha0'.2)‖ =
          ‖((-1 : ℂ) ^ (s - 1) * (t⁻¹ - t'⁻¹)) ^ K *
            p.form j hbs w (KB.slv p.T F j hbs w _ ha0.2) (KB.slv p.T F j hbs w _ ha0'.2)‖ := by
        rw [norm_mul, norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      rw [e, hDL']
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rfl
    rw [li_np p nn F j hbs w _ _ ha0 ha0', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc.le)]
    have hα0 : 0 ≤ Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) *
        Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) / TBB.normC nn w :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hc.le
    calc ‖t⁻¹ - t'⁻¹‖ ^ K * (Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) *
          Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) / TBB.normC nn w *
          ‖p.form j hbs w (KB.slv p.T F j hbs w _ ha0.2) (KB.slv p.T F j hbs w _ ha0'.2)‖)
        = Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) *
          Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) / TBB.normC nn w *
          (‖t⁻¹ - t'⁻¹‖ ^ K *
            ‖p.form j hbs w (KB.slv p.T F j hbs w _ ha0.2) (KB.slv p.T F j hbs w _ ha0'.2)‖) := by ring
      _ ≤ Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) *
          Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) / TBB.normC nn w *
          ∑ n : Fin K → Fin (2 * (j - s) + s + 1), |∏ a, F7.lagCo (grid a) (n a)| *
            ‖KB.pairJ (p.form j hbs w) (ysOf grid n)
              (KB.slv p.T F j hbs (KB.plusW (ysOf grid n) w) _ ha0.2)
              (KB.slv p.T F j hbs (KB.minusW (ysOf grid n) w) _ ha0'.2)‖ :=
          mul_le_mul_of_nonneg_left hnorm hα0
      _ = ∑ n : Fin K → Fin (2 * (j - s) + s + 1), |∏ a, F7.lagCo (grid a) (n a)| *
            (Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t)])) *
              Real.sqrt (TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(s, t')])) / TBB.normC nn w *
            ‖KB.pairJ (p.form j hbs w) (ysOf grid n)
              (KB.slv p.T F j hbs (KB.plusW (ysOf grid n) w) _ ha0.2)
              (KB.slv p.T F j hbs (KB.minusW (ysOf grid n) w) _ ha0'.2)‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
      _ ≤ ∑ n : Fin K → Fin (2 * (j - s) + s + 1), |∏ a, F7.lagCo (grid a) (n a)| *
            Real.sqrt (((ysOf grid n).map nn).prod * ((ysOf grid n).map fun y => nn (y + 1)).prod /
              ((ysOf grid n).map fun y : ℝ => (Wd.qw (M.qC P) (D.positionted w) (y : ℂ)).re).prod) *
            Real.sqrt (TBB.Ew p nn F j (KB.plusW (ysOf grid n) w) (h ++ [(s, t)]) *
              TBB.Ew p nn F j (KB.minusW (ysOf grid n) w) (h ++ [(s, t')])) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hnode n) (abs_nonneg _)
      _ ≤ Λ ^ K * Real.sqrt (TBB.Ew p nn F j (KB.plusW (ysOf grid n₀) w) (h ++ [(s, t)]) *
              TBB.Ew p nn F j (KB.minusW (ysOf grid n₀) w) (h ++ [(s, t')])) := hn₀
      _ ≤ _ := by
          have hl : 0 ≤ Λ ^ K := by
            have hsum0 := hgr.2.2.2
            exact le_trans (Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hsum0
          exact mul_le_mul_of_nonneg_left (sqrt_mul_le_avg _ _ (hEw0 _ _ ha0 hcp₀) (hEw0 _ _ ha0' hcm₀)) hl
  rcases mn_pick Λ ‖t⁻¹ - t'⁻¹‖ _ _ _ K (norm_nonneg _) b1 (fun _ => b2) with h1 | h2
  · exact ⟨w, w, isExt_self P p.l0 Y N K w hw (by omega), isExt_self P p.l0 Y N K w hw (by omega), h1⟩
  · have hlenK : (ysOf grid n₀).length = K := by simp [ysOf]
    exact ⟨KB.plusW (ysOf grid n₀) w, KB.minusW (ysOf grid n₀) w,
      isExt_plusW P p.l0 Y N K w (ysOf grid n₀) hlen hlenK (ysOf_mem grid hgr.2.1 n₀) hcp₀,
      isExt_minusW P p.l0 Y N K w (ysOf grid n₀) hlen hlenK (ysOf_mem grid hgr.2.1 n₀) hcm₀, h2⟩
end Formalism.FourierDecayAlt.P.TBBx5
