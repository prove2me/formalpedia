-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.phase_invariance_of_truncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:02.5572+00:00
-- url     : https://prove2.me/submissions/7641a15c-9634-4468-93a3-ba7f16a73906

import Definitions.hex_7e.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPhaseCut
import Definitions.hex_f0.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTransfer
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSPointwise
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_a2.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLine
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseInvOfCut
import Theorems.hex_d3.hex_57.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_rot_normSq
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
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_e5.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gauge_kappa_line_holds
import Theorems.hex_65.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_radBase_of
import Theorems.hex_a0.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_tz_TT
import Theorems.hex_fe.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_Tr_rep_inv_l
import Theorems.hex_69.hex_45.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_Tr_rep_inv_r
import Theorems.hex_8a.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_DU_base
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_fa.hex_e2.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_mem_domR
import Theorems.hex_bb.hex_10.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_inv_mul
import Theorems.hex_a6.hex_38.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_mul_inv
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_41.hex_c8.Thm_Formalism_FourierDecayAlt_P_NFx4_exp_add
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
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
import Theorems.hex_f0.hex_ad.Thm_Formalism_FourierDecayAlt_P_TheSecStab_theSection_csec
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_5c.hex_dc.Thm_Formalism_FourierDecayAlt_P_radical_reduction_injective
import Theorems.hex_d6.hex_fc.Thm_Formalism_FourierDecayAlt_P_radical_reduction_surjective
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_82.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_rot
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
noncomputable section
open Tr
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
theorem _root_.solution : PhaseInvOfCut := by
  intro hPS hT21 hRR hTR hK hA hD hF Wp Wq _ _ _ _ _ _ P Bs hsec hk X d hAct l hl S hS Pr hPr Bw Bw' hBw hBw' π ρ hUp θ
  have hAct' := hAct
  obtain ⟨hpl, hL, hSt, hRel, hQQ⟩ := hAct'
  have hTz : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' = P.TT := Gauge.GC.tz_TT P Bs hpl
  have hTT : 0 < P.TT := by rw [← hTz]; exact mul_pos Bs.T_pos Bs.T'_pos
  have hcs := Formalism.FourierDecayAlt.P.TheSecStab.theSection_csec (k := P.k) (r := P.r) (by omega) Bs.z_mem Bs.z'_mem
    Bs.T_pos Bs.T'_pos
  rw [← hsec] at hcs
  have hAnn : ∀ ζ ∈ Gauge.GC.Ann P, Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq ζ :=
    fun ζ hζ => by rw [hTz]; exact hζ
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : ℂ, ζ₁ ∈ Gauge.GC.Ann P := by
    refine ⟨((P.TT + 1 : ℝ) : ℂ), ?_⟩
    show P.TT < Complex.normSq ((P.TT + 1 : ℝ) : ℂ)
    rw [Complex.normSq_ofReal]; nlinarith
  have hrotA : ∀ ζ ∈ Gauge.GC.Ann P, rot θ ζ ∈ Gauge.GC.Ann P := by
    intro ζ hζ
    show P.TT < Complex.normSq (rot θ ζ)
    rw [rot_normSq]; exact hζ
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = SSn.nu0 P.k P.r Bs.z Bs.z' Bs.μsec ζ₁ := ⟨_, rfl⟩
  obtain ⟨ν', hν'def⟩ : ∃ ν', ν' = SSn.nu0' P.k P.r Bs.z Bs.z' Bs.μsec ζ₁ := ⟨_, rfl⟩
  obtain ⟨ι, hιdef⟩ : ∃ ι, ι = SSn.io0 P.k P.r Bs.z Bs.z' Bs.μsec ζ₁ := ⟨_, rfl⟩
  have hDc : ∀ ζ ∈ Gauge.GC.Ann P,
      SSn.nu0 P.k P.r Bs.z Bs.z' Bs.μsec ζ = ν ∧ SSn.nu0' P.k P.r Bs.z Bs.z' Bs.μsec ζ = ν' ∧
      SSn.io0 P.k P.r Bs.z Bs.z' Bs.μsec ζ = ι := by
    intro ζ hζ
    rw [hνdef, hν'def, hιdef, hsec]
    exact hD P.k P.r Bs.z Bs.z' (by omega) Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos ζ ζ₁ (hAnn ζ hζ) (hAnn ζ₁ hζ₁)
  have hFc : ∀ ζ ∈ Gauge.GC.Ann P,
      NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ = NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁ := by
    intro ζ hζ
    unfold NF.Fib
    rw [hcs.2 ζ ζ₁ (hAnn ζ hζ) (hAnn ζ₁ hζ₁)]
  obtain ⟨Qr, hKP, hKL⟩ := hK Wp Wq P Bs hsec hk X d hAct Pr hPr
  have hKL1 : ∀ Xf ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁, ∀ σ : M.Ty P,
      (Pr σ ν).comp Xf = Xf.comp (Qr σ) := by
    intro Xf hXf σ
    rw [hνdef]
    exact hKL ζ₁ hζ₁ Xf hXf σ
  have hGT : Gauge.GC.GTHyp P Bs X d := ⟨hpl, hk, hcs, hL, hSt, hRel, hQQ⟩
  have hLine := Gauge.GC.gauge_kappa_line_holds Wp Wq P Bs X d hGT Qr hKP ζ₁ hζ₁
  obtain ⟨Eπ, hEπF, hEπQ, hEπn, hEπsp⟩ := hLine π
  obtain ⟨Eρ, hEρF, hEρQ, hEρn, hEρsp⟩ := hLine ρ
  have hQQr : ∀ σ, (Qr σ).comp (Qr σ) = Qr σ := fun σ => by rw [hKP.1 σ σ, if_pos rfl]
  have hdomZ : ∀ c ∈ OmX P.r, ∀ ζ ∈ Gauge.GC.Ann P,
      ((c, NF.muZ P.k P.r Bs.μsec ζ) : (Fin P.r → ℂ) × Q.Mx P.k P.r) ∈ Q.DomR P.k P.r Bs.z Bs.z' := by
    intro c hc ζ hζ
    have hq : ((c, ζ) : (Fin P.r → ℂ) × ℂ) ∈ NF.QR P.k P.r Bs.z Bs.z' := ⟨hc, hAnn ζ hζ⟩
    exact Formalism.FourierDecayAlt.P.NFRadRedA.mem_domR Bs.z_mem Bs.z'_mem Bs.sec hq

  have hval : ∀ (Ψ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (c : Fin P.r → ℂ), c ∈ OmX P.r →
      ∀ ζ ∈ Gauge.GC.Ann P, (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ) ∈
        NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁ := by
    intro Ψ c hc ζ hζ
    rw [← hFc ζ hζ]
    intro p hp
    have h1 := Ψ.2.2.2 (c, NF.muZ P.k P.r Bs.μsec ζ) (hdomZ c hc ζ hζ) p.1 hp.1 p.2 hp.2.1
    simp only at h1
    rw [hp.2.2] at h1
    exact h1.symm
  have hEρne : Eρ ≠ 0 := by
    intro h0
    rw [h0] at hEρn
    have : B.hsVec (0 : Wq →L[ℂ] Wp) = 0 := (Formalism.FourierDecayAlt.P.JFxI.hsVecL (Wp := Wp) (Wq := Wq)).map_zero
    rw [this, inner_zero_left] at hEρn
    exact zero_ne_one hEρn
  have hRB : NF.RadBase P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' := Gauge.GC.radBase_of P Bs hpl

  have hmk : ∀ E ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁, ∃ Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π',
      ∀ c ∈ OmX P.r, ∀ ζ ∈ Gauge.GC.Ann P, (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ) = E := by
    intro E hE
    have hsecE : ((NF.QR P.k P.r Bs.z Bs.z').indicator fun _ : (Fin P.r → ℂ) × ℂ => E) ∈
        NF.RadSec P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' := by
      refine ⟨(contDiffOn_const (c := E)).congr fun q hq => by simp [Set.indicator_of_mem hq], fun q hq => ?_,
        fun q hq => by simp [Set.indicator_of_notMem hq]⟩
      rw [Set.indicator_of_mem hq, hFc q.2 (by show P.TT < _; rw [← hTz]; exact hq.2)]
      exact hE
    obtain ⟨Φ0, hΦ0, hΦr⟩ :=
      Formalism.FourierDecayAlt.P.radical_reduction_surjective Wp Wq P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' hRB _ hsecE
    refine ⟨⟨Φ0, hΦ0⟩, fun c hc ζ hζ => ?_⟩
    have hq : ((c, ζ) : (Fin P.r → ℂ) × ℂ) ∈ NF.QR P.k P.r Bs.z Bs.z' := ⟨hc, hAnn ζ hζ⟩
    have h := congrFun hΦr (c, ζ)
    simp only [NF.radR, Set.indicator_of_mem hq] at h
    exact h
  let c0 : Fin P.r → ℂ := fun _ => 1
  have hc0 : c0 ∈ OmX P.r := fun _ => one_ne_zero

  obtain ⟨h, h', hh, hh', hsecθ, hh'W⟩ :=
    hPS P.k P.r Bs.z Bs.z' (by omega) Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos θ
  simp only [CP.mu0] at hsecθ
  rw [← hsec] at hsecθ
  have hhi := Formalism.FourierDecayAlt.P.BigCellInversePair.uw_inv hh
  have hhi' := Formalism.FourierDecayAlt.P.BigCellInversePair.uw_inv hh'
  have hμrot : ∀ ζ ∈ Gauge.GC.Ann P, NF.muZ P.k P.r Bs.μsec (rot θ ζ) =
      h * cW P.k P.r θ * NF.muZ P.k P.r Bs.μsec ζ * h' := fun ζ hζ => (hsecθ ζ (hAnn ζ hζ)).2.2
  have hback : ∀ ζ ∈ Gauge.GC.Ann P, cW P.k P.r θ * NF.muZ P.k P.r Bs.μsec ζ =
      h⁻¹ * NF.muZ P.k P.r Bs.μsec (rot θ ζ) * h'⁻¹ := by
    intro ζ hζ
    rw [hμrot ζ hζ]
    calc cW P.k P.r θ * NF.muZ P.k P.r Bs.μsec ζ
        = (h⁻¹ * h) * (cW P.k P.r θ * NF.muZ P.k P.r Bs.μsec ζ) * (h' * h'⁻¹) := by
          rw [Formalism.FourierDecayAlt.P.NFRadRedS.uw_inv_mul hh, Formalism.FourierDecayAlt.P.NFRadRedS.uw_mul_inv hh', Matrix.one_mul, Matrix.mul_one]
      _ = h⁻¹ * (h * cW P.k P.r θ * NF.muZ P.k P.r Bs.μsec ζ * h') * h'⁻¹ := by simp only [Matrix.mul_assoc]
  have hdomC : ∀ c ∈ OmX P.r, ∀ ζ ∈ Gauge.GC.Ann P,
      ((c, cW P.k P.r θ * NF.muZ P.k P.r Bs.μsec ζ) : (Fin P.r → ℂ) × Q.Mx P.k P.r) ∈
        Q.DomR P.k P.r Bs.z Bs.z' := by
    intro c hc ζ hζ
    rw [hback ζ hζ]
    exact Formalism.FourierDecayAlt.P.Qx5.DomR_inv hhi hhi' (hdomZ c hc _ (hrotA ζ hζ))
  obtain ⟨A, hAdef⟩ : ∃ A, A = sandw (Bs.π h) (Bs.π' h') := ⟨_, rfl⟩
  obtain ⟨Ai, hAidef⟩ : ∃ Ai, Ai = sandw (Bs.π h⁻¹) (Bs.π' h'⁻¹) := ⟨_, rfl⟩
  have hAap : ∀ Z : Wq →L[ℂ] Wp, A Z = (Bs.π h).comp (Z.comp (Bs.π' h')) := fun Z => by rw [hAdef]; rfl
  have hAiap : ∀ Z : Wq →L[ℂ] Wp, Ai Z = (Bs.π h⁻¹).comp (Z.comp (Bs.π' h'⁻¹)) := fun Z => by rw [hAidef]; rfl
  have hAAi : ∀ Z : Wq →L[ℂ] Wp, A (Ai Z) = Z := by
    intro Z
    rw [hAap, hAiap]
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply]
    rw [rep_inv_l Bs.π'_rep hh', rep_inv_r Bs.π_rep hh]
  have hAiA : ∀ Z : Wq →L[ℂ] Wp, Ai (A Z) = Z := by
    intro Z
    rw [hAap, hAiap]
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply]
    rw [rep_inv_r Bs.π'_rep hh', rep_inv_l Bs.π_rep hh]

  have hνh : h *ᵥ ν = Complex.exp (-((θ : ℂ) * Complex.I)) • ν := by
    rw [hνdef]; exact (hsecθ ζ₁ (hAnn ζ₁ hζ₁)).1
  have hpos : 0 < PRho.nrmW P.k P.r Bs.z ν := by
    obtain ⟨hνfix, hνν, -, -⟩ := DU.base Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos Bs.sec (hAnn ζ₁ hζ₁)
    unfold PRho.nrmW
    rw [hνdef, hνfix, hνν]; simp
  have hPc : ∀ (σ : M.Ty P) (y : Wp), Pr σ ν (Bs.π h⁻¹ y) = Bs.π h⁻¹ (Pr σ ν y) := by
    intro σ y
    have h1 := hPr.2.1 h hh σ ν
    rw [hνh, (hPr.2.2 ν hpos).1 σ _ (Complex.exp_ne_zero _)] at h1
    have h2 := congrArg (fun T : Wp →L[ℂ] Wp => Bs.π h⁻¹ (T y)) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [rep_inv_l Bs.π_rep hh] at h2
    exact h2.symm
  have hPAi : ∀ (σ : M.Ty P) (Z : Wq →L[ℂ] Wp), (Pr σ ν).comp (Ai Z) = Ai ((Pr σ ν).comp Z) := by
    intro σ Z
    rw [hAiap, hAiap]
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply]
    exact hPc σ _

  have hF4 : ∀ (Ψ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (c : Fin P.r → ℂ), c ∈ OmX P.r → ∀ ζ ∈ Gauge.GC.Ann P,
      (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (cW P.k P.r θ * NF.muZ P.k P.r Bs.μsec ζ) =
        Ai ((Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec (rot θ ζ))) := by
    intro Ψ c hc ζ hζ
    rw [hback ζ hζ, hAiap]
    exact Ψ.2.2.2 (c, NF.muZ P.k P.r Bs.μsec (rot θ ζ)) (hdomZ c hc _ (hrotA ζ hζ)) h⁻¹ hhi h'⁻¹ hhi'
  let Rθ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π' → Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π' := fun Ψ =>
    ⟨fun c g => (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (cW P.k P.r θ * g),
      hRR Wp Wq P.k P.r Bs.z Bs.z' Bs.π Bs.π' Bs.z_mem Bs.z'_mem θ Ψ.1 Ψ.2⟩
  have hRθ : ∀ (Ψ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (c : Fin P.r → ℂ), c ∈ OmX P.r → ∀ ζ ∈ Gauge.GC.Ann P,
      (Rθ Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec ζ) =
        Ai ((Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c (NF.muZ P.k P.r Bs.μsec (rot θ ζ))) := hF4

  have hlineAi : ∀ σ : M.Ty P, ∀ E ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁, E.comp (Qr σ) = E →
      Ai E ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁ ∧ (Ai E).comp (Qr σ) = Ai E := by
    intro σ E hE hEQ
    obtain ⟨Φ, hΦ⟩ := hmk E hE
    have h1 : Ai E ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁ := by
      have h2 := hval (Rθ Φ) c0 hc0 ζ₁ hζ₁
      rw [hRθ Φ c0 hc0 ζ₁ hζ₁, hΦ c0 hc0 _ (hrotA ζ₁ hζ₁)] at h2
      exact h2
    refine ⟨h1, ?_⟩
    rw [← hKL1 _ h1 σ, hPAi, hKL1 E hE σ, hEQ]
  obtain ⟨aπ, hAiπ⟩ : ∃ aπ : ℂ, Ai Eπ = aπ • Eπ :=
    ⟨_, hEπsp _ (hlineAi π Eπ hEπF hEπQ).1 (hlineAi π Eπ hEπF hEπQ).2⟩
  obtain ⟨aρ, hAiρ⟩ : ∃ aρ : ℂ, Ai Eρ = aρ • Eρ :=
    ⟨_, hEρsp _ (hlineAi ρ Eρ hEρF hEρQ).1 (hlineAi ρ Eρ hEρF hEρQ).2⟩
  have haρ : aρ ≠ 0 := by
    intro h0
    apply hEρne
    rw [← hAAi Eρ, hAiρ, h0, zero_smul, map_zero]

  have hAiρ' : ∀ Z ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁, Z.comp (Qr ρ) = Z → Ai Z = aρ • Z := by
    intro Z hZ hZQ
    rw [hEρsp Z hZ hZQ, map_smul, hAiρ, smul_comm]
  obtain ⟨Φ, hΦ⟩ := hmk Eπ hEπF
  have hsum : ∀ σ : M.Ty P, (∑ τ, (Pi.single σ (1 : ℂ) : M.Ty P → ℂ) τ • Qr τ) = Qr σ := by
    intro σ
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [hτ]) (fun h => absurd (Finset.mem_univ σ) h)]
    simp
  have hKπ : (d.κ (Pi.single π 1)).1 Φ = Φ := by
    apply Subtype.ext
    refine Formalism.FourierDecayAlt.P.radical_reduction_injective Wp Wq P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' hRB _
      ((d.κ (Pi.single π 1)).1 Φ).2 _ Φ.2 (funext fun q => ?_)
    by_cases hq : q ∈ NF.QR P.k P.r Bs.z Bs.z'
    · simp only [NF.radR, Set.indicator_of_mem hq]
      have hqA : q.2 ∈ Gauge.GC.Ann P := by show P.TT < _; rw [← hTz]; exact hq.2
      have h1 := hKP.2.2.2 (Pi.single π 1) Φ ⟨(q.1, q.2), hq.1, hqA⟩
      simp only at h1
      rw [h1, hsum, hΦ q.1 hq.1 q.2 hqA, hEπQ]
    · simp only [NF.radR, Set.indicator_of_notMem hq]
  have hΦθ : Rθ Φ = aπ • Φ := by
    apply Subtype.ext
    refine Formalism.FourierDecayAlt.P.radical_reduction_injective Wp Wq P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' hRB _
      (Rθ Φ).2 _ (aπ • Φ).2 (funext fun q => ?_)
    by_cases hq : q ∈ NF.QR P.k P.r Bs.z Bs.z'
    · simp only [NF.radR, Set.indicator_of_mem hq]
      have hqA : q.2 ∈ Gauge.GC.Ann P := by show P.TT < _; rw [← hTz]; exact hq.2
      rw [hRθ Φ q.1 hq.1 q.2 hqA, hΦ q.1 hq.1 _ (hrotA q.2 hqA), hAiπ, Submodule.coe_smul]
      simp only [Pi.smul_apply]
      rw [hΦ q.1 hq.1 q.2 hqA]
    · simp only [NF.radR, Set.indicator_of_notMem hq]

  obtain ⟨Y, hY⟩ : ∃ Y : ℂ, M.xEx P {l} π Y ≠ 0 := by
    refine ⟨((1 + ∑ i ∈ Finset.Icc 1 (P.k - 1), |M.rho P π i| : ℝ) : ℂ), ?_⟩
    unfold M.xEx
    rw [Finset.prod_ne_zero_iff]
    intro i hi h0
    have h2 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
    have hle : |M.rho P π i| ≤ ∑ j ∈ Finset.Icc 1 (P.k - 1), |M.rho P π j| :=
      Finset.single_le_sum (f := fun j => |M.rho P π j|) (fun j _ => abs_nonneg _) (Finset.mem_sdiff.1 hi).1
    linarith [neg_abs_le (M.rho P π i)]

  have hAlg := hA P (Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')) d hRel l hl π ρ hUp Y
  have hAlg1 : (d.κ (Pi.single ρ 1)).1 (X.t Y 1 0 Φ) = M.xEx P {l} π Y • (d.SS l).1 Φ := by
    have h := congrArg (fun x : Q.Pr (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') => x.1 Φ) hAlg
    rw [← hQQ Y] at h
    change ((d.κ (Pi.single ρ 1)).1 * (X.t Y 1 0) * (d.κ (Pi.single π 1)).1) Φ =
      (algebraMap ℂ (Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')) (M.xEx P {l} π Y) *
        ((d.SS l).1 * (d.κ (Pi.single π 1)).1)) Φ at h
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply] at h
    rw [hKπ] at h
    exact h
  obtain ⟨T, hTdef⟩ : ∃ T : ℂ → (Wq →L[ℂ] Wp), ∀ ζ, T ζ =
      (X.t Y 1 0 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ) := ⟨_, fun _ => rfl⟩
  have hTF : ∀ ζ ∈ Gauge.GC.Ann P, T ζ ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁ := by
    intro ζ hζ
    rw [hTdef]
    exact hval _ c0 hc0 ζ hζ
  have hPt : ∀ ζ ∈ Gauge.GC.Ann P, M.xEx P {l} π Y • S ζ Eπ = (T ζ).comp (Qr ρ) := by
    intro ζ hζ
    have e1 := congrArg (fun Ψ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π' =>
      (Ψ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (NF.muZ P.k P.r Bs.μsec ζ)) hAlg1
    have h1 := hKP.2.2.2 (Pi.single ρ 1) (X.t Y 1 0 Φ) ⟨(c0, ζ), hc0, hζ⟩
    simp only at h1 e1
    rw [h1, hsum, Submodule.coe_smul] at e1
    simp only [Pi.smul_apply] at e1
    rw [hS Φ c0 hc0 ζ hζ, hΦ c0 hc0 ζ hζ, ← hTdef] at e1
    exact e1.symm
  have hS2 : ∀ ζ ∈ Gauge.GC.Ann P, S ζ Eπ = (M.xEx P {l} π Y)⁻¹ • (T ζ).comp (Qr ρ) := by
    intro ζ hζ
    rw [← hPt ζ hζ, smul_smul, inv_mul_cancel₀ hY, one_smul]
  have hSF : ∀ ζ ∈ Gauge.GC.Ann P, S ζ Eπ ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁ := by
    intro ζ hζ
    have h := hval ((d.SS l).1 Φ) c0 hc0 ζ hζ
    rw [hS Φ c0 hc0 ζ hζ, hΦ c0 hc0 ζ hζ] at h
    exact h
  have hSQ : ∀ ζ ∈ Gauge.GC.Ann P, (S ζ Eπ).comp (Qr ρ) = S ζ Eπ := by
    intro ζ hζ
    rw [hS2 ζ hζ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hQQr]

  have hTrot : ∀ ζ ∈ Gauge.GC.Ann P,
      Ai (T (rot θ ζ)) = (Complex.exp (-((θ : ℂ) * Complex.I)) * aπ) • T ζ := by
    intro ζ hζ
    have h1 := X.t_apply Y 1 0 Φ (c0, cW P.k P.r θ * NF.muZ P.k P.r Bs.μsec ζ) (hdomC c0 hc0 ζ hζ)
    have h2 := X.t_apply Y 1 0 (Rθ Φ) (c0, NF.muZ P.k P.r Bs.μsec ζ) (hdomZ c0 hc0 ζ hζ)
    have h3 := hT21 P.k P.r Bs.z Bs.z' Bs.z_mem (Wq →L[ℂ] Wp) θ Y ((Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0)
      (NF.muZ P.k P.r Bs.μsec ζ) (hdomZ c0 hc0 ζ hζ).2.1
    simp only at h1 h2
    change _ = Q.tL P.k P.r Bs.z Bs.z' (Fin.last P.r) Y 1 0
      (fun x => (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c0 (cW P.k P.r θ * x)) (NF.muZ P.k P.r Bs.μsec ζ) at h2
    rw [hTdef, ← hF4 (X.t Y 1 0 Φ) c0 hc0 ζ hζ, h1, h3, ← h2, hΦθ, map_smul, Submodule.coe_smul]
    simp only [Pi.smul_apply]
    rw [smul_smul, ← hTdef]
  have hmain : ∀ ζ ∈ Gauge.GC.Ann P,
      Ai (S (rot θ ζ) Eπ) = (Complex.exp (-((θ : ℂ) * Complex.I)) * aπ) • S ζ Eπ := by
    intro ζ hζ
    rw [hS2 _ (hrotA ζ hζ), hS2 ζ hζ, map_smul, ← hKL1 _ (hTF _ (hrotA ζ hζ)) ρ, ← hPAi, hTrot ζ hζ,
      ContinuousLinearMap.comp_smul, hKL1 _ (hTF ζ hζ) ρ, smul_comm]
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = aρ⁻¹ * (Complex.exp (-((θ : ℂ) * Complex.I)) * aπ) := ⟨_, rfl⟩
  have hfin1 : ∀ ζ ∈ Gauge.GC.Ann P, S (rot θ ζ) Eπ = c • S ζ Eπ := by
    intro ζ hζ
    have h1 := hmain ζ hζ
    rw [hAiρ' _ (hSF _ (hrotA ζ hζ)) (hSQ _ (hrotA ζ hζ))] at h1
    rw [hcdef, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ haρ, one_smul]

  obtain ⟨Th, hThdef⟩ : ∃ Th, Th = tht P.k P.r Bs.z Bs.z' Bs.π Bs.π' Bw Bw' ν ν' ι := ⟨_, rfl⟩
  have hTh : A (Th (Ai Eπ)) = Complex.exp ((θ : ℂ) * Complex.I) • Th (A (Ai Eπ)) := by
    rw [hAap, hAap, hThdef, hνdef, hν'def, hιdef]
    exact hTR Wp Wq P Bs hpl hk hsec Bw Bw' hBw hBw' θ h h' hh hh' ζ₁ hζ₁ (hsecθ ζ₁ (hAnn ζ₁ hζ₁)).1
      (hsecθ ζ₁ (hAnn ζ₁ hζ₁)).2.1 hh'W (Ai Eπ)
  obtain ⟨R, hRdef⟩ : ∃ R, R = (Pr ρ ν).comp (Th Eπ) := ⟨_, rfl⟩
  have hThF : Th Eπ ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁ := by
    rw [hThdef, hνdef, hν'def, hιdef]
    exact (hF Wp Wq P Bs hpl hk Pr hPr Bw Bw' hBw hBw' ζ₁ hζ₁ Eπ hEπF ρ).2
  have hRF : R ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ₁ := by
    rw [hRdef, hνdef]
    exact (hF Wp Wq P Bs hpl hk Pr hPr Bw Bw' hBw hBw' ζ₁ hζ₁ _ hThF ρ).1
  have hRQ : R.comp (Qr ρ) = R := by
    rw [hRdef, hKL1 _ hThF ρ, ContinuousLinearMap.comp_assoc, hQQr]
  have hR1 : aπ • R = (Complex.exp ((θ : ℂ) * Complex.I) * aρ) • R := by
    rw [hAAi, hAiπ, map_smul, map_smul] at hTh
    have h1 := congrArg (fun Z => (Pr ρ ν).comp (Ai Z)) hTh
    simp only [map_smul, hAiA] at h1
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, hPAi, ← hRdef, hAiρ' R hRF hRQ, smul_smul] at h1
    exact h1
  have hfin2 : R = c • R := by
    have he : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hcdef, ← mul_assoc, mul_smul, hR1, smul_smul]
    have : aρ⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)) * (Complex.exp ((θ : ℂ) * Complex.I) * aρ) = 1 := by
      calc aρ⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)) * (Complex.exp ((θ : ℂ) * Complex.I) * aρ)
          = (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) * (aρ⁻¹ * aρ) := by ring
        _ = 1 := by rw [he, inv_mul_cancel₀ haρ, one_mul]
    rw [this, one_smul]
  refine ⟨c, fun ζ hζ Xf hXf hXl => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hDc ζ hζ
  obtain ⟨f1, f2, f3⟩ := hDc _ (hrotA ζ hζ)
  rw [f1, f2, f3, e1, e2, e3, ← hThdef]
  rw [e1] at hXl
  rw [hFc ζ hζ] at hXf
  rw [hKL1 Xf hXf π] at hXl
  obtain ⟨x, hx⟩ : ∃ x : ℂ, Xf = x • Eπ := ⟨_, hEπsp Xf hXf hXl⟩
  subst hx
  refine ⟨?_, ?_⟩
  · rw [map_smul, map_smul, hfin1 ζ hζ, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_smul, smul_comm]
  · rw [map_smul, ContinuousLinearMap.comp_smul, ← hRdef, smul_comm, ← hfin2]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
