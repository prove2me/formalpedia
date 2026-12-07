-- Prove2me | solution 1 for GlobalTheory.MidLineParam.midSet_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:21:51.284172+00:00
-- url     : https://prove2.me/submissions/0763b721-aeea-4897-be21-c99ebdb9361c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
import Definitions.hex_0d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryLeviLift
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_3d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatUOfForm
import Definitions.hex_23.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsotropicVectorsTransitiveStatement
import Definitions.hex_ef.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviRationalOfComponentStatement
import Definitions.hex_b2.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearCompositionAdaptedPlanesStatement
import Definitions.hex_28.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleIntegralEquality
import Theorems.hex_5f.hex_d0.Thm_P2M_GlobalTheory_MidLineParam_form_skew__5873cf1d00f6
import Theorems.hex_78.hex_aa.Thm_GlobalTheory_MidLineParam_form_gram
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_MidLineParam_unit_of_inclR
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4e.hex_f3.Thm_GlobalTheory_ConeSmallCT_exists_isReps
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_Cont_CoeffAt_unique
import Theorems.hex_d9.hex_30.Thm_GlobalTheory_Cont_HolValueAt_unique
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_Cont_ValueAt_unique
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_82.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_unique
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_3d.hex_38.Thm_GlobalTheory_Eis_EisCoeffAt_unique
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_Eis_EisValueAt_unique
import Theorems.hex_5e.hex_d4.Thm_GlobalTheory_Eis_ZetaCoeffAt_unique
import Theorems.hex_65.hex_b6.Thm_GlobalTheory_Eis_ZetaValueAt_unique
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_49.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CompletedLStripBounds_IsCompletedL_unique
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_29.hex_a1.Thm_GlobalTheory_LeviElem_form_gram
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_dc.hex_11.Thm_GlobalTheory_LeviRatHerm_decomp
import Theorems.hex_3e.hex_71.Thm_GlobalTheory_LeviUnique_form_add_left
import Theorems.hex_97.hex_cf.Thm_GlobalTheory_LeviUnique_form_smul_left
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a4.hex_e5.Thm_GlobalTheory_MidLineParam_incM_mulVec
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_MidLineParam_incV_add
import Theorems.hex_93.hex_63.Thm_GlobalTheory_MidLineParam_incV_dot_form
import Theorems.hex_20.hex_60.Thm_GlobalTheory_MidLineParam_incV_injective
import Theorems.hex_e3.hex_61.Thm_GlobalTheory_MidLineParam_incV_smul
import Theorems.hex_77.hex_e4.Thm_GlobalTheory_MidLineParam_inclR_injective
import Theorems.hex_82.hex_7b.Thm_GlobalTheory_MidLineParam_mat_inv_mulVec
import Theorems.hex_f3.hex_3d.Thm_GlobalTheory_MidLineParam_mat_mul_mulVec
import Theorems.hex_33.hex_8e.Thm_GlobalTheory_MidLineParam_nontrivial_AE
import Theorems.hex_fb.hex_86.Thm_GlobalTheory_MidLineParam_rat_mulVec
import Theorems.hex_3a.hex_44.Thm_GlobalTheory_MidLineParam_scal_rat
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_44.hex_3a.Thm_GlobalTheory_PlaneLevi_form_add_left
import Theorems.hex_de.hex_04.Thm_GlobalTheory_PlaneLevi_form_add_right
import Theorems.hex_6c.hex_a7.Thm_GlobalTheory_PlaneLevi_form_smul_left
import Theorems.hex_58.hex_dd.Thm_GlobalTheory_PlaneLevi_form_smul_right
import Theorems.hex_f4.hex_1e.Thm_GlobalTheory_PlaneLevi_invol_of_good
import Theorems.hex_14.hex_32.Thm_GlobalTheory_Published_FlathFactorisation_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SgSpan_form_add_right
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_0b.hex_67.Thm_GlobalTheory_SplitUnitary_form_add_left
import Theorems.hex_cb.hex_69.Thm_GlobalTheory_SplitUnitary_form_add_right
import Theorems.hex_9e.hex_cb.Thm_GlobalTheory_T_levi_rational_of_component
import Theorems.hex_de.hex_15.Thm_GlobalTheory_T_rational_isotropic_vectors_transitive
import Theorems.hex_e3.hex_5c.Thm_GlobalTheory_T_shear_composition_adapted_planes
import Theorems.hex_89.hex_e6.Thm_GlobalTheory_ToricDenom_IsClassTerm_unique
import Theorems.hex_d5.hex_6c.Thm_GlobalTheory_TriangleColumns_decomp
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_TriangleRows_decomp
import Theorems.hex_33.hex_3a.Thm_GlobalTheory_UnipComm_det_ne_of_skew
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.CuspBlock.glCast_rfl
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory.MidLineParam GlobalTheory.PlaneLevi
namespace GlobalTheory.MidLineParam
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (V : Spc F E a) (V' : Spc F E b) (W₁' : Spc F E (a + b)), IsTriple B (reG G₁ V V' W₁') X om₁ om₁' →
    ∀ (e : ℕ) (W₂ : Spc F E e) (H₂ : Plane E (a + b) e) (i₀ i₁ : ℕ), H₂.IsAdapted σ B (reG G₁ V V' W₁').W W₂ i₀ i₁ →
    ∀ emb : UA σ G₁.W.J → UA σ G.W.J, (∀ h₁, IsLevi H' 1 h₁ (emb h₁)) →
    ∀ w : UA σ G.W.J, IsSwap H' H₂ w → ∀ nn : AE F E → UA σ G.W.J, IsShear H' H₂ nn →
    ∀ T : Set (UA σ G.W.J), GlobalTheory.ConeSmallCT.IsReps T H'.x →
    ∃ T₁ : Set (UA σ G₁.W.J), T₁ ⊆ ratU σ G₁.W.J ∧ ∃ ε : GlobalTheory.ConeSmallSer.midSet H'.x T ≃ T₁ × E, ∀ t,
      GlobalTheory.ConeSmallSer.StabLn H'.x (w * nn (inclR (F := F) (AF F) (ε t).2) * emb (ε t).1.1 * t.1⁻¹) := by
  intro F E _ _ _ _ _ σ B a b G G₁ H H' hC X om om' om₁ om₁' hTr hTr₁ V V' W₁' hTr₁' e W₂ H₂ i₀ i₁ hH₂ emb hemb w hw nn hnn T hT
  haveI := nontrivial_AE (F := F) (E := E)
  have hσ : ∀ z, σ (σ z) = z := invol_of_good hTr.base
  have hH' := hC.hH'
  have hsk : ∀ i j, σ (G.W.J j i) = -G.W.J i j := hTr.geo.hW.skew
  have hsk₁ : ∀ i j, σ (G₁.W.J j i) = -G₁.W.J i j := hTr₁.geo.hW.skew
  have hdet₁ : G₁.W.J.det ≠ 0 := GlobalTheory.UnipComm.det_ne_of_skew B G₁.W.J hTr₁.geo.hW.sig
  obtain ⟨hdec, hιinj⟩ := GlobalTheory.LeviRatHerm.decomp hTr.geo.hW.lat hH'
  obtain ⟨hdec₂, -⟩ := GlobalTheory.LeviRatHerm.decomp hTr₁'.geo.hW.lat hH₂
  have hx₂x₂ : form σ G₁.W.J H₂.x H₂.x = 0 := hH₂.xx
  have hy₂y₂ : form σ G₁.W.J H₂.y H₂.y = 0 := hH₂.yy
  have hx₂y₂ : form σ G₁.W.J H₂.x H₂.y = 1 := hH₂.xy
  have hyx : form σ G.W.J H'.y H'.x = -1 := by rw [form_skew' hσ hsk, hH'.xy, map_one]
  have hx0 : H'.x ≠ 0 := fun h0 => by
    have := hH'.xy; rw [h0] at this; simp [form] at this

  obtain ⟨T₁, hT₁⟩ := GlobalTheory.ConeSmallCT.exists_isReps F E σ (a + b) G₁.W.J H₂.x

  have hratg : ∀ (γ : UA σ G₁.W.J) (c : E), γ ∈ ratU σ G₁.W.J →
      w * nn (inclR (F := F) (AF F) c) * emb γ ∈ ratU σ G.W.J := fun γ c hγ =>
    mul_mem (mul_mem hw.1 (GlobalTheory.T.shear_composition_adapted_planes F E σ _ _ _ G.W.J H' H₂ hdec hdec₂ nn hnn c))
      (GlobalTheory.T.levi_rational_of_component F E σ _ _ G.W G₁.W H' hdec γ (emb γ) (hemb γ) hγ)

  have hKg : ∀ (γ : UA σ G₁.W.J), γ ∈ ratU σ G₁.W.J → ∃ u : Fin (a + b) → E,
      mat γ⁻¹ *ᵥ incV F H₂.x = incV F u ∧ u ≠ 0 ∧ ∀ c : E,
      mat (w * nn (inclR (F := F) (AF F) c) * emb γ)⁻¹ *ᵥ incV F H'.x = incV F (H'.ι *ᵥ u + (-c) • H'.x) := by
    intro γ hγ
    obtain ⟨Q, hQ, hQf⟩ := rat_mulVec (inv_mem hγ)
    refine ⟨Q *ᵥ H₂.x, hQ _, fun h0 => ?_, fun c => ?_⟩
    · have := hQf H₂.x H₂.y
      rw [h0, hx₂y₂] at this; simp [form] at this
    · apply mat_inv_mulVec
      have h1 : mat γ *ᵥ incV F (Q *ᵥ H₂.x) = incV F H₂.x := by
        rw [← hQ, ← mat_mul_mulVec, mul_inv_cancel]; exact Matrix.one_mulVec _
      have hl := hemb γ
      have he1 : mat (emb γ) *ᵥ incV F H'.x = incV F H'.x := by rw [hl.1]; simp
      have he2 : mat (emb γ) *ᵥ incV F (H'.ι *ᵥ (Q *ᵥ H₂.x)) = incV F (H'.ι *ᵥ H₂.x) := by
        rw [← incM_mulVec, Matrix.mulVec_mulVec, hl.2.2, ← Matrix.mulVec_mulVec, h1, incM_mulVec]
      have hs := (hnn (inclR (F := F) (AF F) c))
      rw [mat_mul_mulVec, mat_mul_mulVec, incV_add, incV_smul, Matrix.mulVec_add, Matrix.mulVec_smul, he1, he2,
        Matrix.mulVec_add, Matrix.mulVec_smul, hs.1, hs.2.1, map_neg, neg_smul, add_neg_cancel_right, hw.2.2.2.1]

  let R : UA σ G.W.J → T₁ × E → Prop := fun t p =>
    GlobalTheory.ConeSmallSer.StabLn H'.x (w * nn (inclR (F := F) (AF F) p.2) * emb p.1.1 * t⁻¹)
  have hRin : ∀ (g t : UA σ G.W.J) (q : Fin (a + (b + 2)) → E) (k : E), k ≠ 0 → mat g⁻¹ *ᵥ incV F H'.x = incV F q →
      mat t⁻¹ *ᵥ incV F H'.x = incV F (k • q) → GlobalTheory.ConeSmallSer.StabLn H'.x (g * t⁻¹) := by
    intro g t q k hk hg ht
    obtain ⟨l, hl⟩ := unit_of_inclR (F := F) hk
    refine ⟨l, ?_⟩
    have hgq : mat g *ᵥ incV F q = incV F H'.x := by
      rw [← hg, ← mat_mul_mulVec, mul_inv_cancel]; exact Matrix.one_mulVec _
    rw [mat_mul_mulVec, ht, incV_smul, Matrix.mulVec_smul, hgq, hl]
  have hRout : ∀ (g t : UA σ G.W.J) (q v : Fin (a + (b + 2)) → E), q ≠ 0 → mat g⁻¹ *ᵥ incV F H'.x = incV F q →
      mat t⁻¹ *ᵥ incV F H'.x = incV F v → GlobalTheory.ConeSmallSer.StabLn H'.x (g * t⁻¹) → ∃ k : E, k ≠ 0 ∧ v = k • q := by
    intro g t q v hq hg ht hst
    obtain ⟨l, hl⟩ := hst
    rw [mat_mul_mulVec, ht] at hl
    have h2 : incV F v = l.1 • incV F q := by
      rw [← mat_inv_mulVec g hl, Matrix.mulVec_smul, hg]
    obtain ⟨k, hk, hv⟩ := scal_rat hq h2
    refine ⟨k, fun h0 => ?_, hv⟩
    rw [h0, map_zero] at hk; exact l.ne_zero hk
  have hq0 : ∀ (u : Fin (a + b) → E) (c : E), u ≠ 0 → H'.ι *ᵥ u + (-c) • H'.x ≠ 0 := by
    intro u c hu h0
    have h1 : form σ G.W.J (H'.ι *ᵥ u + (-c) • H'.x) H'.y = -c := by
      rw [form_add_left, form_smul_left, (hH'.orth u).2, hH'.xy]; ring
    have hz : form σ G.W.J (0 : Fin (a + (b + 2)) → E) H'.y = 0 := by simp [form]
    rw [h0, hz] at h1
    have hc : c = 0 := by linear_combination h1
    rw [hc, neg_zero, zero_smul, add_zero] at h0
    exact hu (hιinj u h0)

  have hfwdE : ∀ t ∈ GlobalTheory.ConeSmallSer.midSet H'.x T, ∃ p : T₁ × E, R t p := by
    intro t ht
    obtain ⟨Q, hQ, hQf⟩ := rat_mulVec (inv_mem (hT.1 ht.1))
    have hvx : form σ G.W.J (Q *ᵥ H'.x) H'.x = 0 := by
      have h := ht.2.2
      unfold GlobalTheory.ConeSmallSer.OrthLn at h
      rw [hQ, incV_dot_form] at h
      exact inclR_injective (h.trans (map_zero _).symm)
    obtain ⟨s, r, u, hsu⟩ := hdec (Q *ᵥ H'.x)
    have hr : r = 0 := by
      have h := hvx
      rw [hsu, form_add_left, form_add_left, form_smul_left, form_smul_left, hH'.xx, (hH'.orth u).1, hyx] at h
      linear_combination -h
    rw [hr, zero_smul, add_zero] at hsu
    have hxu : form σ G.W.J H'.x (H'.ι *ᵥ u) = 0 := by rw [form_skew' hσ hsk, (hH'.orth u).1, map_zero, neg_zero]
    have huu : form σ G₁.W.J u u = 0 := by
      have h1 : form σ G.W.J (Q *ᵥ H'.x) (Q *ᵥ H'.x) = 0 := by rw [hQf, hH'.xx]
      rw [hsu] at h1
      simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, hH'.xx, (hH'.orth u).1, hxu,
        form_gram, hH'.gram, mul_zero, add_zero, zero_add] at h1
      exact h1
    have hu0 : u ≠ 0 := by
      intro hu
      rw [hu, Matrix.mulVec_zero, add_zero] at hsu
      have hs0 : s ≠ 0 := by
        intro hs
        have h1 := hQf H'.x H'.y
        rw [hsu, hs, zero_smul, hH'.xy] at h1
        simp [form] at h1
      apply ht.2.1
      obtain ⟨l, hl⟩ := unit_of_inclR (F := F) (inv_ne_zero hs0)
      refine ⟨l, ?_⟩
      have h1 : mat t⁻¹ *ᵥ incV F (s⁻¹ • H'.x) = incV F H'.x := by
        rw [incV_smul, Matrix.mulVec_smul, hQ, hsu, incV_smul, smul_smul, ← map_mul, inv_mul_cancel₀ hs0, map_one,
          one_smul]
      have h2 := mat_inv_mulVec t⁻¹ h1
      rw [inv_inv] at h2
      rw [h2, incV_smul, hl]
    obtain ⟨g₁, hg₁, μ, hμ, hg₁u⟩ :=
      GlobalTheory.T.rational_isotropic_vectors_transitive F E σ (a + b) G₁.W.J H₂.x H₂.y u hσ hsk₁ hdet₁ hx₂x₂ hy₂y₂ hx₂y₂ hu0 huu
    obtain ⟨γ, ⟨hγT, l, hl⟩, -⟩ := hT₁.2 g₁ hg₁
    have hγ : γ ∈ ratU σ G₁.W.J := hT₁.1 hγT
    obtain ⟨u', hu', hu'0, hK⟩ := hKg γ hγ
    have h3 : mat g₁ *ᵥ incV F (μ⁻¹ • u) = incV F H₂.x := by
      rw [incV_smul, Matrix.mulVec_smul, hg₁u, ← incV_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have h4 : mat g₁ *ᵥ incV F u' = l.1 • incV F H₂.x := by rw [← hu', ← mat_mul_mulVec, hl]
    have h5 : incV F u' = l.1 • incV F (μ⁻¹ • u) := by
      rw [← mat_inv_mulVec g₁ h4, Matrix.mulVec_smul, mat_inv_mulVec g₁ h3]
    obtain ⟨k, -, hk⟩ := scal_rat (smul_ne_zero (inv_ne_zero hμ) hu0) h5
    have hκ : u' = (k * μ⁻¹) • u := by rw [hk, smul_smul]
    have hκ0 : k * μ⁻¹ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hκ; exact hu'0 hκ
    refine ⟨(⟨γ, hγT⟩, -((k * μ⁻¹) * s)), ?_⟩
    refine hRin _ t _ (k * μ⁻¹)⁻¹ (inv_ne_zero hκ0) (hK _) ?_
    have hc1 : (k * μ⁻¹)⁻¹ * (k * μ⁻¹) = 1 := inv_mul_cancel₀ hκ0
    rw [hQ, hsu, hκ, Matrix.mulVec_smul, neg_neg, smul_add, smul_smul, smul_smul, hc1, ← mul_assoc, hc1, one_smul,
      one_mul, add_comm (s • H'.x)]

  have hbwdE : ∀ p : T₁ × E, ∃ t, t ∈ GlobalTheory.ConeSmallSer.midSet H'.x T ∧ R t p := by
    rintro ⟨⟨γ, hγT⟩, c⟩
    have hγ := hT₁.1 hγT
    obtain ⟨u, hu, hu0, hK⟩ := hKg γ hγ
    obtain ⟨t, ⟨htT, l, hl⟩, -⟩ := hT.2 _ (hratg γ c hγ)
    rw [mat_mul_mulVec] at hl
    have ht1 : mat t⁻¹ *ᵥ incV F H'.x = l.1 • incV F (H'.ι *ᵥ u + (-c) • H'.x) := by
      rw [← hK c, ← Matrix.mulVec_smul, mat_inv_mulVec _ hl]
    refine ⟨t, ⟨htT, ?_, ?_⟩, ⟨l, by rw [mat_mul_mulVec]; exact hl⟩⟩
    · rintro ⟨l₀, hl₀⟩
      have h1 : mat t⁻¹ *ᵥ incV F H'.x = (l₀⁻¹).1 • incV F H'.x := by
        apply mat_inv_mulVec
        rw [Matrix.mulVec_smul, hl₀, smul_smul, Units.inv_mul, one_smul]
      rw [h1] at ht1
      have h2 : incV F (H'.ι *ᵥ u + (-c) • H'.x) = (l⁻¹ * l₀⁻¹).1 • incV F H'.x := by
        rw [Units.val_mul, mul_smul, ht1, smul_smul, Units.inv_mul, one_smul]
      obtain ⟨k, -, hk⟩ := scal_rat hx0 h2
      have h3 : H'.ι *ᵥ u = (k + c) • H'.x := by
        calc H'.ι *ᵥ u = (H'.ι *ᵥ u + (-c) • H'.x) + c • H'.x := by rw [neg_smul]; abel
          _ = (k + c) • H'.x := by rw [hk, add_smul]
      have h4 : form σ G.W.J (H'.ι *ᵥ u) H'.y = 0 := (hH'.orth u).2
      rw [h3, form_smul_left, hH'.xy, mul_one] at h4
      rw [h4, zero_smul] at h3
      exact hu0 (hιinj u h3)
    · unfold GlobalTheory.ConeSmallSer.OrthLn
      rw [ht1, smul_dotProduct, incV_dot_form, form_add_left, form_smul_left, (hH'.orth u).1, hH'.xx, mul_zero,
        add_zero, map_zero, smul_zero]

  have hfwdU : ∀ t ∈ T, ∀ p p' : T₁ × E, R t p → R t p' → p = p' := by
    rintro t htT ⟨⟨γ, hγT⟩, c⟩ ⟨⟨γ', hγT'⟩, c'⟩ hp hp'
    have hγ := hT₁.1 hγT
    have hγ' := hT₁.1 hγT'
    obtain ⟨Q, hQ, -⟩ := rat_mulVec (inv_mem (hT.1 htT))
    obtain ⟨u, hu, hu0, hK⟩ := hKg γ hγ
    obtain ⟨u', hu', hu'0, hK'⟩ := hKg γ' hγ'
    obtain ⟨k, hk0, hk⟩ := hRout _ t _ _ (hq0 u c hu0) (hK c) (hQ _) hp
    obtain ⟨k', -, hk'⟩ := hRout _ t _ _ (hq0 u' c' hu'0) (hK' c') (hQ _) hp'
    have e1 : H'.ι *ᵥ u + (-c) • H'.x = (k⁻¹ * k') • (H'.ι *ᵥ u' + (-c') • H'.x) := by
      rw [← smul_smul, ← hk', hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]
    have ec : c = (k⁻¹ * k') * c' := by
      have h := congrArg (fun z => form σ G.W.J z H'.y) e1
      simp only [form_add_left, form_smul_left, (hH'.orth _).2, hH'.xy] at h
      linear_combination -h
    have e2 : H'.ι *ᵥ u = (k⁻¹ * k') • (H'.ι *ᵥ u') := by
      have h := e1
      rw [smul_add, smul_smul, ec, show -((k⁻¹ * k') * c') = (k⁻¹ * k') * -c' by ring] at h
      exact add_right_cancel h
    have eu : u = (k⁻¹ * k') • u' := by
      have h := hιinj (u - (k⁻¹ * k') • u') (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, e2, sub_self])
      exact sub_eq_zero.1 h
    have hκ0 : k⁻¹ * k' ≠ 0 := by
      intro h0; rw [h0, zero_smul] at eu; exact hu0 eu
    have hγγ' : γ = γ' := by
      obtain ⟨lκ, hlκ⟩ := unit_of_inclR (F := F) hκ0
      apply (hT₁.2 γ' hγ').unique
      · refine ⟨hγT, lκ, ?_⟩
        rw [mat_mul_mulVec, hu, eu, incV_smul, Matrix.mulVec_smul, ← hu', ← mat_mul_mulVec, mul_inv_cancel,
          show mat (1 : UA σ G₁.W.J) = 1 from rfl, Matrix.one_mulVec, hlκ]
      · refine ⟨hγT', 1, ?_⟩
        rw [mul_inv_cancel, show mat (1 : UA σ G₁.W.J) = 1 from rfl, Matrix.one_mulVec, Units.val_one, one_smul]
    have huu' : u = u' := by
      subst hγγ'; exact incV_injective (F := F) (hu.symm.trans hu')
    have hκ1 : k⁻¹ * k' = 1 := by
      have h : (k⁻¹ * k' - 1) • u' = 0 := by rw [sub_smul, one_smul, ← eu, huu', sub_self]
      rcases smul_eq_zero.1 h with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hu'0
    rw [hκ1, one_mul] at ec
    subst hγγ'
    rw [ec]

  have hbwdU : ∀ t t' : UA σ G.W.J, t ∈ T → t' ∈ T → ∀ p : T₁ × E, R t p → R t' p → t = t' := by
    intro t t' ht ht' p h h'
    exact (hT.2 _ (hratg p.1.1 p.2 (hT₁.1 p.1.2))).unique ⟨ht, h⟩ ⟨ht', h'⟩
  have hex : ∀ t : GlobalTheory.ConeSmallSer.midSet H'.x T, ∃ p, R t.1 p := fun t => hfwdE t.1 t.2
  choose f hf using hex
  have hinj : Function.Injective f := fun t t' h =>
    Subtype.ext (hbwdU t.1 t'.1 t.2.1 t'.2.1 (f t) (hf t) (by rw [h]; exact hf t'))
  have hsurj : Function.Surjective f := fun p => by
    obtain ⟨t, ht, hR⟩ := hbwdE p
    exact ⟨⟨t, ht⟩, hfwdU t ht.1 _ _ (hf ⟨t, ht⟩) hR⟩
  exact ⟨T₁, hT₁.1, Equiv.ofBijective f ⟨hinj, hsurj⟩, fun t => hf t⟩
end GlobalTheory.MidLineParam
