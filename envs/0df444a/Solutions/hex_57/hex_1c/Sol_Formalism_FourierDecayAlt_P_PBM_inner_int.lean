-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.inner_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:47:18.93365+00:00
-- url     : https://prove2.me/submissions/45a7977f-9009-4af5-baf9-61f2425ccbcf

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
import Theorems.hex_57.hex_51.Thm_Formalism_FourierDecayAlt_P_PBM_Amat_cont
import Theorems.hex_f3.hex_1e.Thm_Formalism_FourierDecayAlt_P_PBM_Amat_inv_cont
import Theorems.hex_c7.hex_56.Thm_Formalism_FourierDecayAlt_P_PBM_norm_psiStar
import Theorems.hex_c9.hex_b8.Thm_Formalism_FourierDecayAlt_P_PBM_psiStar_cont
import Theorems.hex_9b.hex_63.Thm_Formalism_FourierDecayAlt_P_PBM_FgaX_cont
import Theorems.hex_0d.hex_e8.Thm_Formalism_FourierDecayAlt_P_PBM_conjL_apply
import Theorems.hex_a3.hex_2d.Thm_Formalism_FourierDecayAlt_P_PBM_norm_conjL_le
import Theorems.hex_98.hex_0b.Thm_Formalism_FourierDecayAlt_P_PBM_chiL_integrable
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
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
import Theorems.hex_f0.hex_4a.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_unit
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_cb.hex_83.Thm_Formalism_FourierDecayAlt_P_PBM_chiL_int
import Theorems.hex_bf.hex_bb.Thm_Formalism_FourierDecayAlt_P_PBM_chiL_nonneg
import Theorems.hex_b3.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBM_conjS_UT
import Theorems.hex_a5.hex_74.Thm_Formalism_FourierDecayAlt_P_PBM_gv_unit
import Theorems.hex_b2.hex_7d.Thm_Formalism_FourierDecayAlt_P_PBM_integrand_pw
import Theorems.hex_65.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBM_phiC_emb
import Theorems.hex_f1.hex_65.Thm_Formalism_FourierDecayAlt_P_PBM_phiC_mp
import Theorems.hex_84.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBM_uw_mid
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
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
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_38.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux10_norm_psiStar
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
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
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (S : B.RealPlaceData k r Wp Wq) (z0 z0' : Fin (2 * 0 + k + 1) → ℂ)
    (hz : S.z = liftVec k r 0 z0) (hz' : S.z' = liftVec k r 0 z0')
    (σ : Equiv.Perm (Fin r)) (d : Fin r → ℂ) (hd : ∀ a, d a ≠ 0) (γ0 : B.Mat k 0) (hγ0 : γ0 ∈ B.GV k 0)
    (hrel : C6.IsRelevant S (U.mMap k r 0 (U.hMat σ d) γ0)) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (hFc : ContinuousOn F (B.GV k r)) (M : ℝ) (Bs : Set (U.Xi k r 0 0 σ)) (hBs : MeasurableSet Bs)
    (hBsf : U.muXi k r 0 0 σ Bs < ⊤)
    (hdom : ∀ (ξ : U.Xi k r 0 0 σ) (γ : B.Mat k 0), γ ∈ B.GV k 0 →
      ‖F (U.gaXi k 0 σ d ξ (fun a => a.elim0) γ)‖ ≤ Bs.indicator (fun _ => M) ξ)
    (h h' : Mt k r) (hh : Matrix.of h ∈ UWset k r S.z) (hh' : Matrix.of h' ∈ UWset k r S.z') :
    Integrable (fun q : (U.RC k r 0 × (G.UT r → ℂ)) × (U.RC k r 0 × (G.UT r → ℂ)) =>
        theta0 S.z σ.symm (TN k r ((h, q.1), (h', q.2))) •
          D.orbIntegrand S (U.mMap k r 0 (U.hMat σ d) γ0) F (TN k r ((h, q.1), (h', q.2))))
        ((QN k r).prod (QN k r)) ∧
      ∫ q, theta0 S.z σ.symm (TN k r ((h, q.1), (h', q.2))) •
          D.orbIntegrand S (U.mMap k r 0 (U.hMat σ d) γ0) F (TN k r ((h, q.1), (h', q.2)))
        ∂((QN k r).prod (QN k r)) =
        conjL S h h' (U.PhiFun (s := 0) k 0 σ d S.z S.z' F (fun a => a.elim0)
          ((midB r 0 (Matrix.of h))⁻¹ * γ0 * midB r 0 (Matrix.of h'))) ∧
      ∫ q, ‖theta0 S.z σ.symm (TN k r ((h, q.1), (h', q.2))) •
          D.orbIntegrand S (U.mMap k r 0 (U.hMat σ d) γ0) F (TN k r ((h, q.1), (h', q.2)))‖
        ∂((QN k r).prod (QN k r)) ≤ M * (U.muXi k r 0 0 σ Bs).toReal := by
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  set y1 := midB r 0 (Matrix.of h) with hy1
  set y1' := midB r 0 (Matrix.of h') with hy1'
  have hhL : Matrix.of h ∈ UWset k (r + 0) (liftVec k r 0 z0) := by rw [← hz]; exact hh
  have hhL' : Matrix.of h' ∈ UWset k (r + 0) (liftVec k r 0 z0') := by rw [← hz']; exact hh'
  have hy1W : y1 ∈ UWset k 0 z0 := uw_mid r 0 z0 _ hhL
  have hy1W' : y1' ∈ UWset k 0 z0' := uw_mid r 0 z0' _ hhL'
  have uy1 : IsUnit y1.det := gv_unit hy1W.1
  have uy1' : IsUnit y1'.det := gv_unit hy1W'.1
  have hγ' : y1⁻¹ * γ0 * y1' ∈ B.GV k 0 := by
    have hG := Formalism.FourierDecayAlt.P.unitary_group_closed k 0
    exact hG.mul_mem _ (hG.mul_mem _ (hG.inv_mem _ hy1W.1) _ hγ0) _ hy1W'.1
  have hAUT : ∀ x, Amat σ d x ∈ C2.UTset r := conjS_UT hd
  have hAc : ∀ i j, Measurable fun x => Amat σ d x i j := fun i j => ((Amat_cont σ d).matrix_elem i j).measurable
  have hAi : ∀ i j, Measurable fun x => (Amat σ d x)⁻¹ i j :=
    fun i j => ((Amat_inv_cont σ d hd).matrix_elem i j).measurable
  have hmp := phiC_mp σ y1 y1' (Amat σ d) hAUT hAc hAi hy1W.1 hy1W'.1
  have hemb := phiC_emb σ y1 y1' (Amat σ d) hAUT hAc hAi uy1 uy1'
  set g : (U.RC k r 0 × (G.UT r → ℂ)) × (U.RC k r 0 × (G.UT r → ℂ)) → (Wq →L[ℂ] Wp) := fun q =>
    theta0 S.z σ.symm (TN k r ((h, q.1), (h', q.2))) •
      D.orbIntegrand S (U.mMap k r 0 (U.hMat σ d) γ0) F (TN k r ((h, q.1), (h', q.2))) with hg
  set φ : U.Xi k r 0 0 σ → (Wq →L[ℂ] Wp) := fun ξ =>
    U.psiStar k 0 σ S.z S.z' ξ • F (U.gaXi k 0 σ d ξ (fun a => a.elim0) (y1⁻¹ * γ0 * y1')) with hφ
  have hcomp : g ∘ phiC σ y1 y1' (Amat σ d) = fun p => chiL σ.symm p.1 • conjL S h h' (φ p.2) := by
    funext p
    rw [conjL_apply]
    exact integrand_pw S z0 z0' hz hz' σ d hd γ0 hγ0 hrel F h h' hh hh' p

  have hφc : Continuous φ := (psiStar_cont σ S.z S.z').smul (FgaX_cont σ d hd F hFc _ hγ')
  have hφb : ∀ ξ, ‖φ ξ‖ ≤ Bs.indicator (fun _ => M) ξ := by
    intro ξ
    rw [hφ, norm_smul, norm_psiStar, one_mul]
    exact hdom ξ _ hγ'
  have hφi : Integrable φ (U.muXi k r 0 0 σ) := by
    refine Integrable.mono' ((integrableOn_const (C := M) hBsf.ne).integrable_indicator hBs)
      hφc.aestronglyMeasurable (Filter.Eventually.of_forall hφb)
  have hGi : Integrable (fun ξ => conjL S h h' (φ ξ)) (U.muXi k r 0 0 σ) := (conjL S h h').integrable_comp hφi
  have hpi : Integrable (fun p : (C2.Lstidx σ.symm → ℂ) × U.Xi k r 0 0 σ => chiL σ.symm p.1 • conjL S h h' (φ p.2))
      ((volume : Measure (C2.Lstidx σ.symm → ℂ)).prod (U.muXi k r 0 0 σ)) :=
    (chiL_integrable σ.symm).smul_prod hGi
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmp.integrable_comp_emb hemb, hcomp]; exact hpi
  · rw [← hmp.integral_comp hemb g]
    change ∫ p, (g ∘ phiC σ y1 y1' (Amat σ d)) p ∂_ = _
    rw [hcomp]
    dsimp only
    rw [integral_prod_smul (chiL σ.symm) (fun ξ => conjL S h h' (φ ξ)), chiL_int, one_smul,
      (conjL S h h').integral_comp_comm hφi]
    rfl
  · have e1 := hmp.integral_comp hemb (fun q => ‖g q‖)
    rw [← e1]
    have e2 : (fun p => ‖g (phiC σ y1 y1' (Amat σ d) p)‖) = fun p => chiL σ.symm p.1 * ‖conjL S h h' (φ p.2)‖ := by
      funext p
      have := congrFun hcomp p
      simp only [Function.comp_apply] at this
      rw [this, norm_smul, Real.norm_of_nonneg (chiL_nonneg _ _)]
    rw [e2, integral_prod_mul (chiL σ.symm) (fun ξ => ‖conjL S h h' (φ ξ)‖), chiL_int, one_mul]
    calc ∫ ξ, ‖conjL S h h' (φ ξ)‖ ∂(U.muXi k r 0 0 σ) ≤ ∫ ξ, Bs.indicator (fun _ => M) ξ ∂(U.muXi k r 0 0 σ) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((integrableOn_const (C := M) hBsf.ne).integrable_indicator hBs)
            (Filter.Eventually.of_forall fun ξ => (norm_conjL_le S h h' hh hh' _).trans (hφb ξ))
      _ = M * (U.muXi k r 0 0 σ Bs).toReal := by
          rw [integral_indicator hBs, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
end Formalism.FourierDecayAlt.P.PBM
