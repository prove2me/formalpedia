-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.wv_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:22:33.253606+00:00
-- url     : https://prove2.me/submissions/f58d33af-e8d6-4c79-b939-6c9a8bdd27ed

import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
import Theorems.hex_1a.hex_f1.Thm_Formalism_FourierDecayAlt_P_PBG_eqGV_trans
import Theorems.hex_58.hex_0f.Thm_Formalism_FourierDecayAlt_P_PBG_eqGV_add_smul
import Theorems.hex_26.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBG_form_eq
import Theorems.hex_30.hex_2f.Thm_Formalism_FourierDecayAlt_P_PBG_xP_cons0
import Theorems.hex_1a.hex_0c.Thm_Formalism_FourierDecayAlt_P_PBG_xP_cons1
import Theorems.hex_74.hex_d2.Thm_Formalism_FourierDecayAlt_P_PBG_conj_tpow
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_2a.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBFV_waveG_nice
import Theorems.hex_53.hex_e8.Thm_Formalism_FourierDecayAlt_P_PBG_decV_add
import Theorems.hex_ce.hex_0c.Thm_Formalism_FourierDecayAlt_P_PBG_decV_of_nice
import Theorems.hex_e2.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBG_decV_smul
import Theorems.hex_ee.hex_4e.Thm_Formalism_FourierDecayAlt_P_PBG_decV_zero
import Theorems.hex_54.hex_40.Thm_Formalism_FourierDecayAlt_P_PBG_mo_congrGV
import Theorems.hex_85.hex_1f.Thm_Formalism_FourierDecayAlt_P_PBG_onOld_congrGV
import Theorems.hex_f8.hex_47.Thm_Formalism_FourierDecayAlt_P_PBG_onOld_nice
import Theorems.hex_b7.hex_51.Thm_Formalism_FourierDecayAlt_P_PBG_onOld_sum
import Theorems.hex_9e.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBG_onOld_zero
import Theorems.hex_f4.hex_58.Thm_Formalism_FourierDecayAlt_P_PBG_pairJ_formLev_congrGV
import Theorems.hex_71.hex_84.Thm_Formalism_FourierDecayAlt_P_PBG_pairJ_sesq_left
import Theorems.hex_97.hex_ba.Thm_Formalism_FourierDecayAlt_P_PBG_pairJ_sesq_right
import Theorems.hex_c5.hex_ad.Thm_Formalism_FourierDecayAlt_P_PBG_pairJ_sum_sum
import Theorems.hex_75.hex_51.Thm_Formalism_FourierDecayAlt_P_PBG_waveG_congrGV
import Theorems.hex_b6.hex_bf.Thm_Formalism_FourierDecayAlt_P_PBG_waveG_sum
import Theorems.hex_1d.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBG_waveG_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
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
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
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
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (j : ℕ) (hj : j ≤ P.r)
  (w : List C.Letter) (h h' : C.LPt) (hh : D.ptSize h = j) (hh' : D.ptSize h' = j) (s : ℂ)
  (Mo : (Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) →ₗ[ℂ]
      (Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)))
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (hSP : SlicePoly p.T F j hj h hh) (hSP' : SlicePoly p.T F j hj h' hh')
    (hMo : ∀ ε x, (∀ e, JC.NiceCoef (p.T.bs j) ε (x e)) → ∀ e, JC.NiceCoef (p.T.bs j) ε (Mo x e)) (ys : List ℝ) :
    ∃ c : Fin (2 * j + 1) → ℂ, c (Fin.last (2 * j)) = s * Wv p F j hj w h h' hh hh' s Mo ys ∧
      ∀ t : ℝ, Wv p F j hj w h h' hh hh' s Mo (t :: ys) = ∑ q : Fin (2 * j + 1), ((t : ℂ) ^ (q : ℕ)) * c q := by
  obtain ⟨C0, hC0l, hC0n, hC0⟩ := hSP (KB.plusW ys w) true 0 0
  obtain ⟨C1, hC1l, hC1n, hC1⟩ := hSP (KB.plusW ys w) true 0 1
  obtain ⟨D0, hD0l, hD0n, hD0⟩ := hSP' (KB.minusW ys w) false 1 0
  obtain ⟨D1, hD1l, hD1n, hD1⟩ := hSP' (KB.minusW ys w) false 1 1
  set Bs := p.T.bs j with hBs
  set A0 : Fin (j + 1) → Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp) :=
    fun l => KB.waveG Bs s (KB.plusW ys w) (KB.onOld (⇑Mo) ys (C0 l)) with hA0
  set A1 : Fin (j + 1) → Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp) :=
    fun l => KB.waveG Bs s (KB.plusW ys w) (KB.onOld (⇑Mo) ys (C1 l)) + s • KB.waveG Bs s (KB.plusW ys w) (KB.onOld (⇑Mo) ys (C0 l)) with hA1
  have hMoc : ∀ x y, EqGV x y → EqGV (Mo x) (Mo y) := mo_congrGV Bs Mo hMo
  have nA : ∀ (Cf : Fin (j + 1) → Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)),
      (∀ l, ∃ ε, ∀ a, JC.NiceCoef Bs ε (Cf l a)) → ∀ l, DecV (KB.waveG Bs s (KB.plusW ys w) (KB.onOld (⇑Mo) ys (Cf l))) := by
    intro Cf hn l
    obtain ⟨ε, hε⟩ := hn l
    exact decV_of_nice (Formalism.FourierDecayAlt.P.PBFV.waveG_nice Bs ε s (KB.plusW ys w) _
      (onOld_nice Bs ε (⇑Mo) (fun x hx => hMo ε x hx) ys (Cf l) hε))
  have dA0 : ∀ l, DecV (A0 l) := nA C0 hC0n
  have dA1 : ∀ l, DecV (A1 l) := fun l => decV_add (nA C1 hC1n l) (decV_smul s (nA C0 hC0n l))
  have dD0 : ∀ l, DecV (D0 l) := fun l => by obtain ⟨ε, hε⟩ := hD0n l; exact decV_of_nice hε
  have dD1 : ∀ l, DecV (D1 l) := fun l => by obtain ⟨ε, hε⟩ := hD1n l; exact decV_of_nice hε

  have ePlus : ∀ (t : ℝ) (Cf : Fin (j + 1) → Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) (e : Fin 2),
      EqGV (fun a => KB.slv p.T F j hj ((true, t + 0) :: KB.plusW ys w) h hh (Fin.cons e a)) (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • Cf l) →
      EqGV (KB.waveG Bs s (KB.plusW ys w) (KB.onOld (⇑Mo) ys (fun a => KB.slv p.T F j hj ((true, t) :: KB.plusW ys w) h hh (Fin.cons e a))))
        (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • KB.waveG Bs s (KB.plusW ys w) (KB.onOld (⇑Mo) ys (Cf l))) := by
    intro t Cf e hE
    rw [add_zero] at hE
    have h1 := waveG_congrGV Bs s (KB.plusW ys w) _ _ (onOld_congrGV (⇑Mo) hMoc ys _ _ hE)
    rw [onOld_sum, waveG_sum] at h1
    exact h1
  have e0 : ∀ t : ℝ, EqGV (fun e' => xP p F j hj w h hh s Mo (t :: ys) (Fin.cons 0 e'))
      (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • A0 l) := by
    intro t
    rw [xP_cons0]
    exact ePlus t C0 0 (hC0 t)
  have e1 : ∀ t : ℝ, EqGV (fun e' => xP p F j hj w h hh s Mo (t :: ys) (Fin.cons 1 e'))
      (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • A1 l) := by
    intro t
    rw [xP_cons1]
    have := eqGV_add_smul s (ePlus t C1 1 (hC1 t)) (ePlus t C0 0 (hC0 t))
    refine eqGV_trans this (fun a g hg => ?_)
    simp only [hA1, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [smul_comm]

  have hX : ∀ t : ℝ, Wv p F j hj w h h' hh hh' s Mo (t :: ys) =
      ∑ l : Fin (j + 1), ∑ m : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) * ((t : ℂ) ^ (m : ℕ)) *
        (KB.pairJ (p.form j hj w) ys (A1 l) (D0 m) - KB.pairJ (p.form j hj w) ys (A0 l) (D1 m)) := by
    intro t
    show KB.pairJ (p.form j hj w) ys (fun e => xP p F j hj w h hh s Mo (t :: ys) (Fin.cons 1 e))
        (fun e => xM p F j hj w h' hh' (t :: ys) (Fin.cons 0 e)) -
      KB.pairJ (p.form j hj w) ys (fun e => xP p F j hj w h hh s Mo (t :: ys) (Fin.cons 0 e))
        (fun e => xM p F j hj w h' hh' (t :: ys) (Fin.cons 1 e)) = _
    rw [form_eq]
    have c1 := pairJ_formLev_congrGV p.T (M.sgn P p.l0) ⟨j, Nat.lt_succ_of_le hj⟩ w ys
      (fun e => xP p F j hj w h hh s Mo (t :: ys) (Fin.cons 1 e)) (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • A1 l)
      (fun e => xM p F j hj w h' hh' (t :: ys) (Fin.cons 0 e)) (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • D0 l)
      (e1 t) (hD0 t)
    have c2 := pairJ_formLev_congrGV p.T (M.sgn P p.l0) ⟨j, Nat.lt_succ_of_le hj⟩ w ys
      (fun e => xP p F j hj w h hh s Mo (t :: ys) (Fin.cons 0 e)) (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • A0 l)
      (fun e => xM p F j hj w h' hh' (t :: ys) (Fin.cons 1 e)) (∑ l : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) • D1 l)
      (e0 t) (hD1 t)
    rw [c1, c2]
    rw [pairJ_sum_sum P p.T (M.sgn P p.l0) ⟨j, Nat.lt_succ_of_le hj⟩ w ys _ _ _ _ A1 D0 dA1 dD0,
      pairJ_sum_sum P p.T (M.sgn P p.l0) ⟨j, Nat.lt_succ_of_le hj⟩ w ys _ _ _ _ A0 D1 dA0 dD1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [conj_tpow]
    ring
  set X : Fin (j + 1) → Fin (j + 1) → ℂ := fun l m =>
    KB.pairJ (p.form j hj w) ys (A1 l) (D0 m) - KB.pairJ (p.form j hj w) ys (A0 l) (D1 m) with hXdef
  refine ⟨fun q => ∑ l : Fin (j + 1), ∑ m : Fin (j + 1), if l.val + m.val = q.val then X l m else 0, ?_, fun t => ?_⟩
  ·
    dsimp only
    rw [Finset.sum_eq_single (Fin.last j)]
    · rw [Finset.sum_eq_single (Fin.last j)]
      · rw [if_pos (by simp; omega)]
        have z0 : ∀ (y : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)), DecV y →
            KB.pairJ (p.form j hj w) ys 0 y = 0 := by
          intro y hy
          have := pairJ_sesq_left P p.T (M.sgn P p.l0) ⟨j, Nat.lt_succ_of_le hj⟩ w ys 0 0 y 1 decV_zero decV_zero hy
          rw [one_smul, add_zero, one_mul, ← form_eq p j hj w] at this
          linear_combination -this
        have z1 : ∀ (x : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)), DecV x →
            KB.pairJ (p.form j hj w) ys x 0 = 0 := by
          intro x hx
          have := pairJ_sesq_right P p.T (M.sgn P p.l0) ⟨j, Nat.lt_succ_of_le hj⟩ w ys x 0 0 1 hx decV_zero decV_zero
          rw [one_smul, add_zero, map_one, one_mul, ← form_eq p j hj w] at this
          linear_combination -this
        have hA1l : A1 (Fin.last j) = 0 + s • xP p F j hj w h hh s Mo ys := by
          simp only [hA1, hC1l, hC0l, if_pos, show ((1 : Fin 2) = 0) = False from by decide, if_false,
            onOld_zero, waveG_zero]
          rfl
        have hD0l' : D0 (Fin.last j) = xM p F j hj w h' hh' ys := by rw [hD0l, if_pos rfl]; rfl
        have hD1l' : D1 (Fin.last j) = 0 := by rw [hD1l]; simp
        have dxP : DecV (xP p F j hj w h hh s Mo ys) := by
          have h1 := dA1 (Fin.last j)
          rw [hA1l, zero_add] at h1
          have h2 := nA C0 hC0n (Fin.last j)
          simp only [hC0l, if_pos] at h2
          exact h2
        have dxM : DecV (xM p F j hj w h' hh' ys) := by rw [← hD0l']; exact dD0 _
        simp only [hXdef]
        rw [hA1l, hD0l', hD1l', z1 _ (dA0 _)]
        have := pairJ_sesq_left P p.T (M.sgn P p.l0) ⟨j, Nat.lt_succ_of_le hj⟩ w ys 0 (xP p F j hj w h hh s Mo ys)
          (xM p F j hj w h' hh' ys) s decV_zero dxP dxM
        rw [← form_eq p j hj w] at this
        rw [this, z0 _ dxM]
        simp only [Wv]
        ring
      · intro m _ hm
        rw [if_neg]
        have := m.isLt
        have hm' : m.val ≠ j := fun e => hm (Fin.ext (by simp [e]))
        simp; omega
      · simp
    · intro l _ hl
      apply Finset.sum_eq_zero
      intro m _
      rw [if_neg]
      have := l.isLt
      have := m.isLt
      have hl' : l.val ≠ j := fun e => hl (Fin.ext (by simp [e]))
      simp; omega
    · simp
  ·
    have key : ∀ l m : Fin (j + 1), ∑ q : Fin (2 * j + 1), ((t : ℂ) ^ (q : ℕ)) * (if l.val + m.val = q.val then X l m else 0) =
        ((t : ℂ) ^ (l : ℕ)) * ((t : ℂ) ^ (m : ℕ)) * X l m := by
      intro l m
      rw [Finset.sum_eq_single ⟨l.val + m.val, by omega⟩]
      · rw [if_pos rfl, pow_add]
      · intro q _ hq
        rw [if_neg, mul_zero]
        intro e
        exact hq (Fin.ext e.symm)
      · simp
    rw [hX t]
    calc ∑ l : Fin (j + 1), ∑ m : Fin (j + 1), ((t : ℂ) ^ (l : ℕ)) * ((t : ℂ) ^ (m : ℕ)) * X l m
        = ∑ l : Fin (j + 1), ∑ m : Fin (j + 1), ∑ q : Fin (2 * j + 1),
            ((t : ℂ) ^ (q : ℕ)) * (if l.val + m.val = q.val then X l m else 0) := by
          simp only [key]
      _ = ∑ q : Fin (2 * j + 1), ∑ l : Fin (j + 1), ∑ m : Fin (j + 1),
            ((t : ℂ) ^ (q : ℕ)) * (if l.val + m.val = q.val then X l m else 0) := by
          refine (Finset.sum_congr rfl (fun l _ => Finset.sum_comm)).trans ?_
          exact Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.mul_sum]
end Formalism.FourierDecayAlt.P.PBG
