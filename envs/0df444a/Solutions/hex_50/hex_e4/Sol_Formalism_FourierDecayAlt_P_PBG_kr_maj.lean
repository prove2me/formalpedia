-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.kr_maj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:27:23.468124+00:00
-- url     : https://prove2.me/submissions/87f8d86e-9dbc-460d-aa12-fbb67c14dd3e

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_af.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothWordsAll
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_da.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDomainMeasurable
import Definitions.hex_f7.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLevelMinors
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JacquetRaisingOperator
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Theorems.hex_e8.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBG_inSS_pR
import Theorems.hex_e1.hex_3e.Thm_Formalism_FourierDecayAlt_P_PBG_sgs_pR
import Theorems.hex_67.hex_60.Thm_Formalism_FourierDecayAlt_P_PBG_rw_rho_bound
import Theorems.hex_a0.hex_b8.Thm_Formalism_FourierDecayAlt_P_PBG_rw_rho_zero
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
import Theorems.hex_06.hex_af.Thm_Formalism_FourierDecayAlt_P_B4_cc_nonneg
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_81.hex_52.Thm_Formalism_FourierDecayAlt_P_B6_gN_continuous
import Theorems.hex_b1.hex_9f.Thm_Formalism_FourierDecayAlt_P_B6_gN_mul_le
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_70.hex_be.Thm_Formalism_FourierDecayAlt_P_B6_inv_eq_hermitian_form_conjTranspose
import Theorems.hex_86.hex_65.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_gN_inv_le
import Theorems.hex_87.hex_a7.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_gN_unit
import Theorems.hex_91.hex_49.Thm_Formalism_FourierDecayAlt_P_HeisenbergLevelMinors_norm_le_gN
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_82.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ff.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_mul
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
import Theorems.hex_f1.hex_b6.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_gN_mul_le
import Theorems.hex_95.hex_e9.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_norm_le_gN
import Theorems.hex_15.hex_d0.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_le_gN
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f3.hex_38.Thm_Formalism_FourierDecayAlt_P_Ux8_cc_nonneg
import Theorems.hex_c9.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Asm_gN_unit
import Theorems.hex_d2.hex_52.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_gN_nonneg
import Theorems.hex_95.hex_1b.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_compact
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_2c.hex_10.Thm_P2M_PI_MirrorSection__uh_mul_4992d70a4799
import Theorems.hex_6f.hex_c5.Thm_PI_PolynomialProperness_GN_gN_mul_le
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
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
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (Bs : RealPlaceData k r Wp Wq) {F : Mat k r → (Wq →L[ℂ] Wp)} {C : Set (Mat k r)} (hC : IsCompact C)
    (hz : ∀ g ∈ GV k r, g ∉ C → F g = 0) {m : ℕ} {c : ℝ} (hc : CCle 0 m F c) {K : Set (Mat k r)} (hK : IsCompact K)
    (hKG : K ⊆ GV k r) :
    ∃ β : Mt k r × Mt k r → ℝ, Integrable β (Bs.μW'.prod Bs.μN) ∧ (∀ ξ, 0 ≤ β ξ) ∧
      ∀ v : List (Mat k r), (∀ X ∈ v, unitLie k r X) → v.length ≤ m → ∀ q ∈ K, ∀ ξ, InR Bs ξ →
        ‖Rw v (rho Bs (pR ξ) F) q‖ ≤ β ξ := by
  classical
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarW'
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarN
  set μ := Bs.μW'.prod Bs.μN with hμ
  have hW := Formalism.FourierDecayAlt.P.weyl_subgroup_compact k r Bs.z' Bs.z'_mem Bs.T'_pos
  set φ : Mat k r × Mat k r × Mat k r → Mat k r :=
    fun t => (Hpk k r * t.1ᴴ * Hpk k r) * t.2.1 * (Hpk k r * t.2.2ᴴ * Hpk k r) with hφ
  have hφc : Continuous φ :=
    ((continuous_const.matrix_mul continuous_fst.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
      (continuous_snd.fst) |>.matrix_mul
      ((continuous_const.matrix_mul continuous_snd.snd.matrix_conjTranspose).matrix_mul continuous_const)
  set Kn := φ '' (K ×ˢ C ×ˢ UWset k r Bs.z') with hKn
  have hKnc : IsCompact Kn := (hK.prod (hC.prod hW)).image hφc
  set S' : Set (Mt k r × Mt k r) := {ξ | (Matrix.of ξ.2 : Mat k r) ∈ Kn} with hS'
  have hS'c : IsClosed S' :=
    hKnc.isClosed.preimage (show Continuous (fun ξ : Mt k r × Mt k r => (Matrix.of ξ.2 : Mat k r)) from continuous_snd)
  have hS'm : MeasurableSet S' := hS'c.measurableSet
  have hWm : Bs.μW' Set.univ < ⊤ := by
    have h1 : Bs.μW' {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'} < ⊤ :=
      Bs.haarW'.finite_compact _ hW
    calc Bs.μW' Set.univ ≤ Bs.μW' {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'} +
          Bs.μW' {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'}ᶜ := by
          rw [← Set.union_compl_self {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'}]
          exact measure_union_le _ _
      _ < ⊤ := by
          have h2 : Bs.μW' {x : Mt k r | (Matrix.of x : Mat k r) ∈ UWset k r Bs.z'}ᶜ = 0 := Bs.haarW'.conc
          rw [h2, add_zero]; exact h1
  have hNm : Bs.μN {x : Mt k r | (Matrix.of x : Mat k r) ∈ Kn} < ⊤ := Bs.haarN.finite_compact _ hKnc
  have hS'fin : μ S' < ⊤ := by
    have e : S' = Set.univ ×ˢ {x : Mt k r | (Matrix.of x : Mat k r) ∈ Kn} := by
      ext ξ; simp [hS']
    rw [e, hμ, Measure.prod_prod]
    exact ENNReal.mul_lt_top hWm hNm

  obtain ⟨M1, hM1⟩ := hKnc.exists_bound_of_continuousOn (Formalism.FourierDecayAlt.P.B6.gN_continuous (k := k) (r := r)).continuousOn
  obtain ⟨M2, hM2⟩ := hW.exists_bound_of_continuousOn (Formalism.FourierDecayAlt.P.B6.gN_continuous (k := k) (r := r)).continuousOn
  set B : ℝ := gN (Hpk k r) ^ 2 * (|M1| * |M2|) ^ 2 * ((2 * r + k + 1 : ℕ) : ℝ) + 1 with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ gN (Hpk k r) ^ 2 * (|M1| * |M2|) ^ 2 * ((2 * r + k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hc0 : 0 ≤ c := cc_nonneg hc
  set β : Mt k r × Mt k r → ℝ := S'.indicator (fun _ => c * B ^ m) with hβ
  refine ⟨β, (integrableOn_const (μ := μ) (s := S') (C := c * B ^ m) hS'fin.ne).integrable_indicator hS'm,
    fun ξ => Set.indicator_nonneg (fun _ _ => by positivity) ξ, fun v hv hl q hq ξ hξ => ?_⟩
  have hqG : q ∈ GV k r := hKG hq
  have hp := inSS_pR Bs hξ
  by_cases hqC : sgs (pR ξ) q ∈ C
  · have hmem : ξ ∈ S' := by
      show (Matrix.of ξ.2 : Mat k r) ∈ Kn
      rw [sgs_pR] at hqC
      refine ⟨(q, q * (Matrix.of ξ.2 : Mat k r) * (Matrix.of ξ.1 : Mat k r), (Matrix.of ξ.1 : Mat k r)),
        ⟨hq, hqC, hξ.1⟩, ?_⟩
      have hyu : IsUnit q.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hqG
      have hhu : IsUnit (Matrix.of ξ.1 : Mat k r).det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hξ.1.1
      simp only [hφ]
      rw [← Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hqG, ← Formalism.FourierDecayAlt.P.B6.inv_eq_hermitian_form_conjTranspose hξ.1.1]
      rw [show q⁻¹ * (q * (Matrix.of ξ.2 : Mat k r) * (Matrix.of ξ.1 : Mat k r)) * (Matrix.of ξ.1 : Mat k r)⁻¹ =
        (q⁻¹ * q) * (Matrix.of ξ.2 : Mat k r) * ((Matrix.of ξ.1 : Mat k r) * (Matrix.of ξ.1 : Mat k r)⁻¹) by
          simp only [Matrix.mul_assoc]]
      rw [Matrix.nonsing_inv_mul _ hyu, Matrix.mul_nonsing_inv _ hhu, Matrix.one_mul, Matrix.mul_one]
    rw [hβ, Set.indicator_of_mem hmem]

    have hAd : ∀ X, unitLie k r X → ‖AdR (pR ξ) X‖ ≤ B := by
      intro X hX
      set s := (Matrix.of ξ.2 : Mat k r) * (Matrix.of ξ.1 : Mat k r) with hs
      have hsG : s ∈ GV k r := Formalism.QuantumDeterminants.WeylGroupFacts.uh_mul hξ.2.1 hξ.1.1
      have e : AdR (pR ξ) X = s⁻¹ * X * s := by simp [AdR, sR, pR, hs]
      rw [e]
      have g1 : gN (Matrix.of ξ.2 : Mat k r) ≤ |M1| := by
        have := hM1 _ hmem; rw [Real.norm_eq_abs, abs_of_nonneg (Formalism.FourierDecayAlt.P.B6.gN_nonneg _)] at this
        exact this.trans (le_abs_self _)
      have g2 : gN (Matrix.of ξ.1 : Mat k r) ≤ |M2| := by
        have := hM2 _ hξ.1; rw [Real.norm_eq_abs, abs_of_nonneg (Formalism.FourierDecayAlt.P.B6.gN_nonneg _)] at this
        exact this.trans (le_abs_self _)
      have gs : gN s ≤ |M1| * |M2| :=
        (Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _).trans (mul_le_mul g1 g2 (Formalism.FourierDecayAlt.P.B6.gN_nonneg _) (abs_nonneg _))
      have gi : gN s⁻¹ ≤ gN (Hpk k r) ^ 2 * gN s := Formalism.FourierDecayAlt.P.HeisenbergLevelMinors.gN_inv_le hsG
      have gX : gN X ≤ ((2 * r + k + 1 : ℕ) : ℝ) := Formalism.FourierDecayAlt.P.HeisenbergLevelMinors.gN_unit hX.2
      have h0 := Formalism.FourierDecayAlt.P.B6.gN_nonneg s
      calc ‖s⁻¹ * X * s‖ ≤ gN (s⁻¹ * X * s) := Formalism.FourierDecayAlt.P.HeisenbergLevelMinors.norm_le_gN _
        _ ≤ gN (s⁻¹ * X) * gN s := Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _
        _ ≤ (gN s⁻¹ * gN X) * gN s :=
            mul_le_mul_of_nonneg_right (Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _) h0
        _ ≤ (gN (Hpk k r) ^ 2 * (|M1| * |M2|) * ((2 * r + k + 1 : ℕ) : ℝ)) * (|M1| * |M2|) := by
            have a1 : gN s⁻¹ ≤ gN (Hpk k r) ^ 2 * (|M1| * |M2|) :=
              gi.trans (mul_le_mul_of_nonneg_left gs (by positivity))
            exact mul_le_mul (mul_le_mul a1 gX (Formalism.FourierDecayAlt.P.B6.gN_nonneg _) (by positivity)) gs h0 (by positivity)
        _ ≤ B := by rw [hBdef]; nlinarith [sq_nonneg (|M1| * |M2|), Formalism.FourierDecayAlt.P.B6.gN_nonneg (Hpk k r)]
    refine (rw_rho_bound Bs hc hp hAd v hv hl hqG).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hl) hc0
  · rw [rw_rho_zero Bs hC.isClosed hz hp v hv hqG hqC, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) ξ
end Formalism.FourierDecayAlt.P.PBG
