-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.spectral_fundamental_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:37:03.801987+00:00
-- url     : https://prove2.me/submissions/27e17dba-a745-45bf-a488-6944829ae310

import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_43.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACHaarPos
import Definitions.hex_0d.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSFund
import Theorems.hex_b7.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_zeta_compact
import Theorems.hex_d7.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_haar_pos
import Theorems.hex_bd.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_dxc_pos
import Theorems.hex_86.hex_f5.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_hsVec_ne_zero
import Theorems.hex_7a.hex_14.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsMul_mem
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
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_fb.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutSE_hsVec_sub_rd
import Theorems.hex_04.hex_39.Thm_Formalism_FourierDecayAlt_P_CutSE_ipF_contOn
import Theorems.hex_b7.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutSE_ipF_integrable
import Theorems.hex_6d.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutSE_radIp_eq_prod
import Theorems.hex_3b.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_hsVec_smul
import Theorems.hex_a6.hex_3f.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_nonneg
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_ac.hex_f9.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_isOpen_O
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b7.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx5_Glev_closed
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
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
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDSFund := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Φ₁ Φ₂ hEq x₀ hx₀
  subst hz hz' hπ hπ'
  have hμ := hD.2.1
  have hσ := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite hμ
  by_contra hne
  let Δ : RadSp P.k P.r D.z D.z' D.π D.π' := Φ₁ - Φ₂
  have hΔ0 : (Δ : Fn P.k P.r (Wq →L[ℂ] Wp)) x₀.1 x₀.2 ≠ 0 := by
    simp only [Δ, Submodule.coe_sub, Pi.sub_apply]
    exact sub_ne_zero.2 hne

  have hOm : IsOpen (OmX P.r) := by
    have : OmX P.r = ⋂ l, {c : Fin P.r → ℂ | c l ≠ 0} := by ext c; simp [OmX]
    rw [this]; exact isOpen_iInter_of_finite fun l => isOpen_ne_fun (continuous_apply l) continuous_const

  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOm x₀.1 hx₀.1
  let χb : ContDiffBump x₀.1 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hχO : Metric.closedBall x₀.1 (ε / 2) ⊆ OmX P.r :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεO

  let ζ₀ := zetaL P.k P.r D.z D.z' (Fin.last P.r) x₀.2
  have hζ₀ : ζ₀ ∈ JCx2.rbO (Tz P.k P.r D.z) (Tz P.k P.r D.z') := by
    have := hx₀.2.2
    unfold GGl at this
    show Tz P.k P.r D.z * Tz P.k P.r D.z' < Complex.normSq ζ₀
    linarith
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (JCx2.rb_isOpen_O _ _) ζ₀ hζ₀
  let ηb : ContDiffBump ζ₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hKz : IsCompact (Metric.closedBall ζ₀ (δ / 2)) := isCompact_closedBall _ _
  have hKzA : Metric.closedBall ζ₀ (δ / 2) ⊆ JCx2.rbO (Tz P.k P.r D.z) (Tz P.k P.r D.z') :=
    (Metric.closedBall_subset_ball (by linarith)).trans hδO
  obtain ⟨K', hK'c, hK'D, hK'⟩ := rds_zeta_compact D hKz hKzA

  let Ψ : RadSp P.k P.r D.z D.z' D.π D.π' := ⟨_, rdsMul_mem χb ηb χb.contDiff ηb.contDiff Δ⟩
  have hΨv : ∀ c g, (Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g =
      ((χb c * ηb (zetaL P.k P.r D.z D.z' (Fin.last P.r) g) : ℝ) : ℂ) • (Δ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g :=
    fun _ _ => rfl
  have hΨ : RTest Ψ := by
    refine ⟨Metric.closedBall x₀.1 (ε / 2) ×ˢ (K' ∩ Glev P.k P.r (Fin.last P.r)),
      (isCompact_closedBall _ _).prod (hK'c.inter_right (Qx5.Glev_closed _)), ?_, ?_⟩
    · rintro x ⟨hx1, hx2, hx3⟩
      exact ⟨hχO hx1, hx3, hK'D hx2⟩
    · intro x hx
      rw [hΨv]
      by_cases hxD : x ∈ DomR P.k P.r D.z D.z'
      · have hcoef : χb x.1 * ηb (zetaL P.k P.r D.z D.z' (Fin.last P.r) x.2) = 0 := by
          by_cases h1 : x.1 ∈ Metric.closedBall x₀.1 (ε / 2)
          · have h2 : x.2 ∉ K' := fun h2 => hx ⟨h1, h2, hxD.2.1⟩
            have h3 : zetaL P.k P.r D.z D.z' (Fin.last P.r) x.2 ∉ Metric.closedBall ζ₀ (δ / 2) :=
              fun h3 => h2 (hK' x.2 hxD.2.1 hxD.2.2 h3)
            have h4 : ηb (zetaL P.k P.r D.z D.z' (Fin.last P.r) x.2) = 0 := by
              rw [← Function.notMem_support, ηb.support_eq]
              exact fun h5 => h3 (Metric.ball_subset_closedBall h5)
            rw [h4, mul_zero]
          · have h4 : χb x.1 = 0 := by
              rw [← Function.notMem_support, χb.support_eq]
              exact fun h5 => h1 (Metric.ball_subset_closedBall h5)
            rw [h4, zero_mul]
        rw [hcoef]; simp
      · rw [Δ.2.1 x hxD, smul_zero]

  have h1 := hEq Ψ hΨ
  rw [radIp_eq_prod hμ Φ₁ Ψ hΨ, radIp_eq_prod hμ Φ₂ Ψ hΨ] at h1
  have hsub : ∫ p, ipF Δ Ψ p ∂((dxc P.r).prod μ) = 0 := by
    have e : ipF Δ Ψ = fun p => ipF Φ₁ Ψ p - ipF Φ₂ Ψ p := by
      funext p
      simp only [ipF, Δ, Submodule.coe_sub, Pi.sub_apply, hsVec_sub_rd, inner_sub_left]
    rw [e, integral_sub (ipF_integrable hμ Φ₁ Ψ hΨ) (ipF_integrable hμ Φ₂ Ψ hΨ), h1, sub_self]

  let f : (Fin P.r → ℂ) × Mt P.k P.r → ℝ := fun p =>
    (χb p.1 * ηb (zetaL P.k P.r D.z D.z' (Fin.last P.r) (Matrix.of p.2))) *
      ‖B.hsVec ((Δ : Fn P.k P.r (Wq →L[ℂ] Wp)) p.1 (Matrix.of p.2))‖ ^ 2
  have hf : ∀ p, ipF Δ Ψ p = (f p : ℂ) := by
    intro p
    simp only [ipF, hΨv, rds_hsVec_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, f]
    push_cast
    rfl
  have hfi : Integrable f ((dxc P.r).prod μ) := by
    have := (ipF_integrable hμ Δ Ψ hΨ).re
    simpa [hf] using this
  have hf0 : ∫ p, f p ∂((dxc P.r).prod μ) = 0 := by
    have e : (fun p => ipF Δ Ψ p) = fun p => ((f p : ℝ) : ℂ) := funext hf
    rw [e, integral_complex_ofReal] at hsub
    exact_mod_cast hsub
  have hfnn : 0 ≤ f := fun p =>
    mul_nonneg (mul_nonneg (χb.nonneg) (ηb.nonneg)) (sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg hfnn hfi).1 hf0

  let p₀ : (Fin P.r → ℂ) × Mt P.k P.r := (x₀.1, x₀.2)
  have hp₀D : p₀ ∈ DomRt P.k P.r D.z D.z' := hx₀
  have hfp₀ : 0 < f p₀ := by
    refine mul_pos (mul_pos (χb.pos_of_mem_ball (Metric.mem_ball_self χb.rOut_pos))
      (ηb.pos_of_mem_ball (Metric.mem_ball_self ηb.rOut_pos))) ?_
    exact pow_pos (norm_pos_iff.2 (rds_hsVec_ne_zero hΔ0)) 2
  have hfc : ContinuousOn f (DomRt P.k P.r D.z D.z') := by
    have e : f = fun p => Complex.re (ipF Δ Ψ p) := by funext p; rw [hf]; simp
    rw [e]
    exact Complex.continuous_re.comp_continuousOn (ipF_contOn Δ Ψ)
  have hev : ∀ᶠ p in 𝓝[DomRt P.k P.r D.z D.z'] p₀, 0 < f p := (hfc p₀ hp₀D).eventually (lt_mem_nhds hfp₀)
  obtain ⟨O, hOo, hp₀O, hOsub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨A, Bo, hA, hB, hA0, hB0, hAB⟩ := isOpen_prod_iff.1 hOo p₀.1 p₀.2 hp₀O
  let A' := A ∩ OmX P.r
  let B' := Bo ∩ {x : Mt P.k P.r | 0 < GGl P.k P.r D.z D.z' (Matrix.of x)}
  have hA' : IsOpen A' := hA.inter hOm
  have hB' : IsOpen B' := hB.inter (isOpen_lt continuous_const (Qx5.GGl_continuous P.k P.r D.z D.z'))
  have hGl : IsClosed {x : Mt P.k P.r | (Matrix.of x : Mx P.k P.r) ∈ Glev P.k P.r (Fin.last P.r)} :=
    Qx5.Glev_closed _
  have hbox : A' ×ˢ (B' ∩ {x : Mt P.k P.r | (Matrix.of x : Mx P.k P.r) ∈ Glev P.k P.r (Fin.last P.r)}) ⊆
      {p | ¬ f p = (0 : (Fin P.r → ℂ) × Mt P.k P.r → ℝ) p} := by
    rintro p ⟨⟨hpA, hpO⟩, ⟨hpB, hpG⟩, hpL⟩
    have hpD : p ∈ DomRt P.k P.r D.z D.z' := ⟨hpO, hpL, hpG⟩
    exact (hOsub ⟨hAB ⟨hpA, hpB⟩, hpD⟩).ne'
  have hnull := measure_mono_null hbox (ae_iff.1 hae)
  rw [Measure.prod_prod, measure_inter_conull (show μ {x : Mt P.k P.r |
      (Matrix.of x : Mx P.k P.r) ∈ Glev P.k P.r (Fin.last P.r)}ᶜ = 0 from hμ.conc)] at hnull
  have hApos : 0 < dxc P.r A' := rds_dxc_pos hA' ⟨x₀.1, hA0, hx₀.1⟩ Set.inter_subset_right
  have hBpos : 0 < μ B' := rds_haar_pos hμ hx₀.2.1 hB' ⟨hB0, hx₀.2.2⟩
  exact (ENNReal.mul_pos hApos.ne' hBpos.ne').ne' hnull
end Formalism.FourierDecayAlt.P.CutSE
