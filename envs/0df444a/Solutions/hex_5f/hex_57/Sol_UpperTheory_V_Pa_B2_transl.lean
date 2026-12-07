-- Prove2me | solution 1 for UpperTheory.V.Pa.B2.transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:46:51.297593+00:00
-- url     : https://prove2.me/submissions/28b0ff5f-0e06-4514-94ff-1d4039bedc47

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_d7.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_TranslGen
import Definitions.hex_80.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_TranslDD
import Definitions.hex_f9.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdExExt
import Definitions.hex_d5.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_EvIff
import Definitions.hex_95.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_GaloisLiftMemFirstOrderDeformations
import Definitions.hex_42.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_PolZCases
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Definitions.hex_49.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_Transl
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_81.hex_7b.Thm_GlobalTheory_Published_TameSymbol_of_equiv
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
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
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_c3.hex_fb.Thm_UpperTheory_V_Pa_B2_cmm_mem
import Theorems.hex_1d.hex_35.Thm_UpperTheory_V_Pa_B2_epsPrimeEtaMatrix_add
import Theorems.hex_95.hex_1c.Thm_UpperTheory_V_Pa_B2_epsPrimeEtaMatrix_apply_eq_zero_iff
import Theorems.hex_65.hex_3b.Thm_UpperTheory_V_Pa_B2_epsPrimeEtaMatrix_injective_pair
import Theorems.hex_64.hex_e1.Thm_UpperTheory_V_Pa_B2_epsPrimeEtaMatrix_smul
import Theorems.hex_e5.hex_ee.Thm_UpperTheory_V_Pa_B2_epsPrimeEtaMatrix_sub
import Theorems.hex_30.hex_78.Thm_UpperTheory_V_Pa_B2_evenOddBlockMatrix_mem_adjointDeformSubspace
import Theorems.hex_3e.hex_6f.Thm_UpperTheory_V_Pa_B2_exists_evenOddBlock_decomposition_of_mem
import Theorems.hex_cb.hex_2f.Thm_UpperTheory_V_Pa_B2_isLocallyConstant_rho1_of_algebraMap_pow_eq_zero
import Theorems.hex_48.hex_6a.Thm_UpperTheory_V_Pa_B2_neg_transpose_epsPrimeEtaMatrix
import Theorems.hex_7e.hex_2f.Thm_UpperTheory_V_Pa_B2_od_diag
import Theorems.hex_d3.hex_57.Thm_UpperTheory_V_Pa_B2_rho1_conj_block_matrix
import Theorems.hex_ed.hex_fd.Thm_UpperTheory_V_Pa_B2_rho1_conj_block_zero
import Theorems.hex_56.hex_59.Thm_UpperTheory_V_Pa_B2_translGen
import Theorems.hex_da.hex_34.Thm_UpperTheory_V_Pa_B2_urLift
import Theorems.hex_57.hex_d8.Thm_UpperTheory_V_Pa_B2_weyl_conj_block_matrix
import Theorems.hex_51.hex_42.Thm_UpperTheory_V_Pa_adEx
import Theorems.hex_11.hex_e3.Thm_UpperTheory_V_Pa_adicLC
import Theorems.hex_10.hex_78.Thm_UpperTheory_V_Pa_ok1
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_Pa_okX
import Theorems.hex_66.hex_a0.Thm_UpperTheory_V_Pa_polZ
import Theorems.hex_e0.hex_bd.Thm_UpperTheory_V_Pa_rho1
import Theorems.hex_54.hex_85.Thm_UpperTheory_V_Pa_tri
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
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
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
section SlopeTestRemainingChoices
variable {l : ℕ} [Fact l.Prime] {L : Loc} {G G0 : Glob l L}
private theorem char_K (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [Finite K] [Algebra ℤ_[l] K] : (l : K) = 0 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have hpp : p.Prime := CharP.char_is_prime K p
  by_cases e : p = l
  · subst e; exact CharP.cast_eq_zero K p
  · have hc : l.Coprime p := (Nat.coprime_primes Fact.out hpp).2 (Ne.symm e)
    have := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hc)).map (algebraMap ℤ_[l] K)
    rw [map_natCast, CharP.cast_eq_zero] at this
    exact absurd this not_isUnit_zero
private theorem two_unit {A : Type} [CommRing A] (hl : l ≠ 2) (h : (l : A) = 0) : IsUnit (2 : A) := by
  obtain ⟨s, hs⟩ := (Fact.out : l.Prime).odd_of_ne_two hl
  refine IsUnit.of_mul_eq_one (-(s : A)) ?_
  rw [hs] at h
  push_cast at h
  linear_combination -h
private theorem cases_G (γ : G.Γ) : ∃ g : G.G₀, γ = g ∨ γ = g * G.c := by
  by_cases h : γ ∈ G.η.ker
  · exact ⟨⟨γ, h⟩, Or.inl rfl⟩
  · refine ⟨⟨γ * G.c, ?_⟩, Or.inr (by simp only [mul_assoc, G.c_sq, mul_one])⟩
    rw [MonoidHom.mem_ker] at h ⊢
    rw [map_mul, G.η_c, (Int.units_eq_one_or (G.η γ)).resolve_left h]
    simp
private theorem cont_rep {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
    [DiscreteTopology M] (ρ : Representation A G.Γ M) (hk : ∀ᶠ g : G.G₀ in nhds 1, ∀ m, ρ g m = m) :
    ContAction ρ := by
  have e3 : Filter.map (Subtype.val : G.G₀ → G.Γ) (nhds 1) = nhds 1 :=
    G.η_open.isOpenEmbedding_subtypeVal.map_nhds_eq 1
  have hk' : ∀ᶠ g : G.Γ in nhds 1, ∀ m, ρ g m = m := by rw [← e3, eventually_map]; exact hk
  refine continuous_prod_of_discrete_right.2 fun m => ?_
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun g0 => ?_)
  have hc : Tendsto (fun g => g0⁻¹ * g) (nhds g0) (nhds 1) := by
    have : Continuous fun g : G.Γ => g0⁻¹ * g := by fun_prop
    simpa using this.tendsto g0
  filter_upwards [hc.eventually hk'] with g hg
  have : g = g0 * (g0⁻¹ * g) := by simp
  show ρ g m = ρ g0 m
  rw [this, map_mul, Module.End.mul_apply, hg]
private theorem lc_pi {Γ R ι : Type} [TopologicalSpace Γ] [Finite ι] (f : Γ → ι → R)
    (h : ∀ i, IsLocallyConstant fun g => f g i) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g0
  filter_upwards [Filter.eventually_all.2 fun i => (h i).eventually_eq g0] with g hg
  exact funext hg
variable {h : G.Hom G0} {n : ℕ} {x : NP G0.frame n} (k : Kap x) {X : Type} [CommRing X] [Algebra x.A X]
  {D : Dat x.A (plOf G)}
private theorem iota_val (o : IsOd h x X D) (m) :
    (iota k o m : Matrix (Fin n) (Fin n) (DD X k.g)) = mk2 (fun _ => 0) (o.e m) := rfl
private theorem iota_inj (o : IsOd h x X D) : Function.Injective (iota k o) := fun _ _ e =>
  o.e.injective (Subtype.ext (epsPrimeEtaMatrix_injective_pair (congrArg Subtype.val e)).2)
private theorem iota_range (o : IsOd h x X D) (M : W2 n x.A X k.g x.a) (Z)
    (e : (M : Matrix (Fin n) (Fin n) (DD X k.g)) = mk2 (fun _ => 0) Z) : M ∈ LinearMap.range (iota k o) := by
  obtain ⟨P, Z', -, hZ, e'⟩ := exists_evenOddBlock_decomposition_of_mem M.2
  refine ⟨o.e.symm ⟨Z', hZ⟩, Subtype.ext ?_⟩
  rw [iota_val, LinearEquiv.apply_symm_apply, e, (epsPrimeEtaMatrix_injective_pair (e.symm.trans e')).2]
private theorem triN_iff (v : L.Vl) (M : W2 n x.A X k.g x.a) :
    M ∈ triN k v ↔ ∀ i j, j < i → (k.wi1 X v * (M : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v) i j = 0 :=
  ⟨fun h _ _ e => h e, fun h i j e => h i j e⟩
private theorem triN_conj (v : L.Vl) (g : L.Gv v) (M M' : W2 n x.A X k.g x.a) (hM : M ∈ triN k v)
    (e : (M' : Matrix (Fin n) (Fin n) (DD X k.g)) = k.ρ1 X (G0.φ v g) * M * k.ρ1 X (G0.φ v g⁻¹)) : M' ∈ triN k v := by
  show (k.wi1 X v * (M' : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v).BlockTriangular id
  have t : ∀ g : L.Gv v, (k.wi1 X v * k.ρ1 X (G0.φ v g) * k.w1 X v).BlockTriangular id := fun g i j e =>
    ((tri l G0.frame n x k X v).1 g).1 i j e
  have e2 : ∀ P Q Z : Matrix (Fin n) (Fin n) (DD X k.g), k.wi1 X v * (P * Z * Q) * k.w1 X v =
      (k.wi1 X v * P * k.w1 X v) * (k.wi1 X v * Z * k.w1 X v) * (k.wi1 X v * Q * k.w1 X v) := by
    intro P Q Z
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (k.w1 X v) (k.wi1 X v), ((rho1 l G0.frame n x k X).2.2.2.1 v).2, Matrix.one_mul]
  rw [e, e2]
  exact ((t g).mul hM).mul (t g⁻¹)
private theorem sum_smul_block_matrix {ι : Type} (s : Finset ι) (c : ι → x.A) (P : ι → Fin k.g → Matrix (Fin n) (Fin n) X)
    (Z : ι → Matrix (Fin n) (Fin n) X) :
    ∑ i ∈ s, c i • mk2 (P i) (Z i) = mk2 (fun j => ∑ i ∈ s, c i • P i j) (∑ i ∈ s, c i • Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Matrix.ext fun _ _ => rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [ih, epsPrimeEtaMatrix_smul, epsPrimeEtaMatrix_add]
private theorem diag0 (v : L.Vl) (E : W2 n x.A X k.g x.a) {P Z} (i : Fin n)
    (e : (E : Matrix (Fin n) (Fin n) (DD X k.g)) = mk2 P Z) (hP : ∀ j, (x.wiX X v * P j * x.wX X v) i i = 0) :
    (k.wi1 X v * (E : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v) i i = 0 := by
  obtain ⟨P', Z', hP', hZ, e5⟩ := exists_evenOddBlock_decomposition_of_mem E.2
  obtain ⟨rfl, rfl⟩ := epsPrimeEtaMatrix_injective_pair (e5.symm.trans e)
  rw [e5, weyl_conj_block_matrix, epsPrimeEtaMatrix_apply_eq_zero_iff]
  exact ⟨hP, od_diag (x := x) X v (add_mem hZ (cmm_mem k X v hP')) i⟩
private theorem fixV (o : IsOd h x X D) (v : L.Vl) (E : W2 n x.A X k.g x.a) {P Z}
    (e : (E : Matrix (Fin n) (Fin n) (DD X k.g)) = mk2 P Z)
    (hP : ∀ j a b, b < a → (x.wiX X v * P j * x.wX X v) a b = 0) : ∃ m, E - iota k o m ∈ triN k v := by
  obtain ⟨P', Z', hP', hZ, e5⟩ := exists_evenOddBlock_decomposition_of_mem E.2
  obtain ⟨rfl, rfl⟩ := epsPrimeEtaMatrix_injective_pair (e5.symm.trans e)
  refine ⟨o.e.symm ⟨Z' + cmm k X v P', add_mem hZ (cmm_mem k X v hP')⟩, (triN_iff k v _).2 fun a b hab => ?_⟩
  rw [Submodule.coe_sub, iota_val, LinearEquiv.apply_symm_apply, e5, epsPrimeEtaMatrix_sub, weyl_conj_block_matrix, epsPrimeEtaMatrix_apply_eq_zero_iff]
  simp only [sub_zero]
  exact ⟨fun j => hP j a b hab, by simp⟩
private theorem kerV' (o : IsOd h x X D) (v : L.Vl) (m') : D.π (.inl v) m' = 0 ↔ iota k o m' ∈ triN k v := by
  refine (o.kerV v m').trans (Iff.trans ?_ (triN_iff k v _).symm)
  simp only [iota_val, weyl_conj_block_matrix, epsPrimeEtaMatrix_apply_eq_zero_iff, cmm, mul_zero, zero_mul, sub_self, Finset.sum_const_zero,
    add_zero, Matrix.zero_apply, implies_true, true_and]
private theorem sum_diag {A X ι : Type} [CommRing A] [CommRing X] [Algebra A X] [Fintype ι] {n : ℕ} (c : ι → A)
    (a b : Matrix (Fin n) (Fin n) X) (P : ι → Matrix (Fin n) (Fin n) X) (i : Fin n)
    (h : ∀ s, (a * P s * b) i i = 0) : (a * (∑ s, c s • P s + 0) * b) i i = 0 := by
  simp only [add_zero, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, h, smul_zero, Finset.sum_const_zero]
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
set_option maxHeartbeats 300000
namespace UpperTheory.V.Pa.B2
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (X : Type) [CommRing X] [Algebra x.A X] [Finite X] (D : Dat x.A (plOf G)) (e : ℕ) (z : Fin e → Fin k.g → G.G₀ → Matrix (Fin n) (Fin n) X), l ≠ 2 → (∃ m : ℕ, algebraMap x.A X (x.t ^ m) = 0) → IsOd h x X D → (∀ u, UrAx l (L.Ju u)) → (∀ i j, z i j ∈ SelP h x X) → ∃ ξ : Fin e → D.selmerSecondCocycles, ∀ c : Fin e → x.A, ((∑ i, c i • ξ i : D.selmerSecondCocycles) : D.C2) ∈ D.selmerSecondCoboundaries → ∃ Ψ ∈ Sel2 h X k, ∀ j γ a b, (Ψ γ a b).ep' j = (∑ i, c i • z i j γ) a b := by
  rintro l _ L G G0 h n x k X _ _ _ D e z hl ⟨m, hm⟩ o hur hz
  have hA : (l : x.A) = 0 := by rw [← map_natCast (algebraMap x.K x.A), char_K l x.K, map_zero]
  obtain ⟨rep, had⟩ := adEx l G.frame x.A _ n _ _ _ (ok1 l L G G0 h n x k X 1).2.2
  obtain ⟨repE, hadE⟩ := adEx l G.frame x.A X n _ _ _ (okX l L G G0 h n x X 1).1
  have ha : ∀ (g : G.G₀) (Z : W2 n x.A X k.g x.a), (rep g Z : Matrix (Fin n) (Fin n) (DD X k.g)) =
      k.ρ1 X (h.p₀ g) * Z * k.ρ1 X (h.p₀ g⁻¹) := fun g Z => by
    simpa only [MonoidHom.one_apply, map_one, one_smul] using had.1 g Z
  have hc : ∀ Z : W2 n x.A X k.g x.a, (rep G.c Z : Matrix (Fin n) (Fin n) (DD X k.g)) =
      -(Z : Matrix (Fin n) (Fin n) (DD X k.g))ᵀ := fun Z => by
    simpa only [MonoidHom.one_apply, map_one, one_smul] using had.2 Z
  have haE : ∀ (g : G.G₀) (Z : Ev x.A X n x.a), (repE g Z : Matrix (Fin n) (Fin n) X) =
      x.ρX X (h.p₀ g) * Z * x.ρX X (h.p₀ g⁻¹) := fun g Z => by
    simpa only [MonoidHom.one_apply, map_one, one_smul] using hadE.1 g Z
  have hcE : ∀ Z : Ev x.A X n x.a, (repE G.c Z : Matrix (Fin n) (Fin n) X) = -(Z : Matrix (Fin n) (Fin n) X)ᵀ :=
    fun Z => by simpa only [MonoidHom.one_apply, map_one, one_smul] using hadE.2 Z
  have hp : Continuous h.p₀ := (h.cont.comp continuous_subtype_val).subtype_mk _
  have hφ : ∀ v g, h.p₀ (G.φ v g) = G0.φ v g := fun v g => Subtype.ext (h.φ v g)
  have hφu : ∀ v g, h.p₀ (G.φu v g) = G0.φu v g := fun v g => Subtype.ext (h.φu v g)
  obtain ⟨r1, -, -, -, r5⟩ := rho1 l G0.frame n x k X
  letI : TopologicalSpace (W2 n x.A X k.g x.a) := ⊥
  haveI : DiscreteTopology (W2 n x.A X k.g x.a) := ⟨rfl⟩
  haveI : Finite (DD X k.g) := Finite.of_equiv _ DD.equiv.symm
  have hcont : ContAction rep := by
    refine cont_rep rep ?_
    filter_upwards [((isLocallyConstant_rho1_of_algebraMap_pow_eq_zero k X m hm).comp_continuous hp).eventually_eq 1,
      ((isLocallyConstant_rho1_of_algebraMap_pow_eq_zero k X m hm).comp_continuous (hp.comp continuous_inv)).eventually_eq 1] with g h1 h2 Z
    apply Subtype.ext
    simp only [Function.comp, inv_one, map_one, r1] at h1 h2
    rw [ha, h1, h2, one_mul, mul_one]
  let M : FRep x.A G.Γ := { X := W2 n x.A X k.g x.a, ρ := rep, cont := hcont }
  have he : ∀ γ m, iota k o (D.M.ρ γ m) = rep γ (iota k o m) := by
    have e1 : ∀ (g : G.G₀) m, iota k o (D.M.ρ g m) = rep g (iota k o m) := fun g m =>
      Subtype.ext (by rw [ha, iota_val, iota_val, o.act, rho1_conj_block_zero])
    have e2 : ∀ m, iota k o (D.M.ρ G.c m) = rep G.c (iota k o m) := fun m =>
      Subtype.ext (by rw [hc, iota_val, iota_val, o.actc, neg_transpose_epsPrimeEtaMatrix]; simp)
    intro γ m
    obtain ⟨g, rfl | rfl⟩ := cases_G γ
    · exact e1 g m
    · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, e1, e2]
  have eqv : ∀ γ (Mx : W2 n x.A X k.g x.a) (P : Fin k.g → Ev x.A X n x.a) Z,
      (Mx : Matrix (Fin n) (Fin n) (DD X k.g)) = mk2 (fun j => P j) Z →
      ∃ Z', (rep γ Mx : Matrix (Fin n) (Fin n) (DD X k.g)) = mk2 (fun j => repE γ (P j)) Z' := by
    have e1 : ∀ (γ : G.G₀) (Mx : W2 n x.A X k.g x.a) (P : Fin k.g → Ev x.A X n x.a) Z,
        (Mx : Matrix (Fin n) (Fin n) (DD X k.g)) = mk2 (fun j => P j) Z →
        ∃ Z', (rep γ Mx : Matrix (Fin n) (Fin n) (DD X k.g)) = mk2 (fun j => repE γ (P j)) Z' := by
      intro γ Mx P Z e
      simp only [ha, haE, e]
      exact rho1_conj_block_matrix k X _ _ _ _
    intro γ Mx P Z e
    obtain ⟨g, rfl | rfl⟩ := cases_G γ
    · exact e1 g Mx P Z e
    · simp only [map_mul, Module.End.mul_apply]
      exact e1 g _ (fun j => repE G.c (P j)) _ (by simp only [hc, hcE, e, neg_transpose_epsPrimeEtaMatrix]; rfl)
  have hy : ∀ i j, ∃ y ∈ Zl repE, y G.c = 0 ∧ ∀ g : G.G₀, (y g : Matrix (Fin n) (Fin n) X) = z i j g := by
    intro i j
    obtain ⟨a1, a2, a3, a4, -, -⟩ := hz i j
    refine (polZ l G.frame x.A X n _ _ _ repE hadE).1 (z i j) a1
      (lc_pi _ fun a => lc_pi _ fun b => (adicLC _ _ _ m _ (by rw [← map_pow, hm])).1 (a2 a b))
      (fun g g' => by simpa only [MonoidHom.one_apply, map_one, one_smul] using a3 g g')
      (fun g => by simpa only [MonoidHom.one_apply, map_one, one_smul] using a4 g)
  choose y hy1 hy2 hy3 using hy
  choose Y hY1 hY2 using fun i j v => (hz i j).2.2.2.2.2 v
  let sec : (Fin k.g → Ev x.A X n x.a) → W2 n x.A X k.g x.a := fun P =>
    ⟨mk2 (fun j => P j) 0, evenOddBlockMatrix_mem_adjointDeformSubspace (fun j => (P j).2) (zero_mem _)⟩
  let xs : Fin e → G.Γ → W2 n x.A X k.g x.a := fun i γ => sec fun j => y i j γ
  have hxs : ∀ i, Continuous (xs i) := fun i =>
    ((lc_pi (fun γ j => y i j γ) fun j => (hy1 i j).1).comp sec).continuous
  have hd : ∀ i s, d1 M.ρ (xs i) s ∈ LinearMap.range (iota k o) := by
    rintro i ⟨g, g'⟩
    obtain ⟨Z', e⟩ := eqv g (xs i g') _ _ rfl
    refine iota_range k o _ (Z' - 0 + 0) ?_
    show ((rep g (xs i g') : Matrix (Fin n) (Fin n) (DD X k.g)) - mk2 (fun j => y i j (g * g')) 0 +
      mk2 (fun j => y i j g) 0) = _
    rw [e, epsPrimeEtaMatrix_sub, epsPrimeEtaMatrix_add]
    congr 1
    funext j
    rw [(hy1 i j).2, Submodule.coe_add]
    abel
  let Ys : Fin e → L.Vl → W2 n x.A X k.g x.a := fun i v => sec fun j => ⟨Y i j v, hY1 i j v⟩
  have hJ : ∀ u, ∀ g ∈ L.Ju u, ∀ Z, rep (G.φu u g) Z = Z := fun u g hg Z => Subtype.ext (by
    rw [ha, ← map_inv, hφu, hφu, r5 u _ ⟨g, hg, rfl⟩, r5 u _ ⟨g⁻¹, inv_mem hg, rfl⟩, one_mul, mul_one])
  have hU : ∀ i u, ∃ b : L.Gu u → W2 n x.A X k.g x.a, (Continuous b ∧
      ∀ g g', b (g * g') = b g + rep (G.φu u g) (b g')) ∧ (∀ g ∈ L.Ju u, b g = 0) ∧
      ∀ g, xs i (G.φu u g) - b g ∈ LinearMap.range (iota k o) := by
    intro i u
    have cφ : Continuous fun g => (G.φu u g : G.Γ) := continuous_subtype_val.comp (G.φu_cont u)
    refine urLift (hur u) { X := W2 n x.A X k.g x.a, ρ := rep.comp (G.η.ker.subtype.comp (G.φu u))
                            cont := hcont.comp (cφ.prodMap continuous_id) }
      (fun m => by rw [← Nat.cast_smul_eq_nsmul x.A, hA, zero_smul]) (hJ u) (LinearMap.range (iota k o)) ?_
      (fun g => xs i (G.φu u g)) ((hxs i).comp cφ) ?_ fun g hg => iota_range k o _ 0 ?_
    · rintro g _ ⟨m, rfl⟩
      exact ⟨_, he _ m⟩
    · rintro ⟨g, g'⟩
      have := hd i (G.φu u g, G.φu u g')
      rw [d1_apply, ← Subgroup.coe_mul, ← map_mul] at this
      exact this
    · show mk2 (fun j => (y i j (G.φu u g) : Matrix (Fin n) (Fin n) X)) 0 = _
      simp only [hy3, fun j => (hz i j).2.2.2.2.1 u _ ⟨g, hg, rfl⟩]
  choose bU hb1 hb2 hb3 using hU
  have hV : ∀ i v (g : L.Gv v), ∃ Z, ((xs i (G.φ v g) - (rep (G.φ v g) (Ys i v) - Ys i v) : W2 n x.A X k.g x.a) :
      Matrix (Fin n) (Fin n) (DD X k.g)) =
      mk2 (fun j => z i j (G.φ v g) - dY G.frame (fun g => x.ρX X (h.p₀ g)) (Y i j v) (G.φ v g)) Z := by
    intro i v g
    obtain ⟨Z', e⟩ := eqv (G.φ v g) (Ys i v) _ _ rfl
    refine ⟨0 - (Z' - 0), ?_⟩
    show mk2 (fun j => y i j (G.φ v g)) 0 - ((rep (G.φ v g) (Ys i v) : Matrix (Fin n) (Fin n) (DD X k.g)) -
      mk2 (fun j => Y i j v) 0) = _
    rw [e, epsPrimeEtaMatrix_sub, epsPrimeEtaMatrix_sub]
    simp only [hy3, haE, dY]
  let N : (plOf G).ι → Submodule x.A M.X := fun w => match w with
    | .inl v => triN k v
    | .inr _ => ⊥
  let b : Fin e → ∀ w, (plOf G).G w → M.X := fun i w => match w with
    | .inl v => fun g : L.Gv v => rep (G.φ v g) (Ys i v) - Ys i v
    | .inr u => bU i u
  refine (translGen D M (iota k o) (iota_inj k o) he N ?_ ?_ G.c G.c_sq (two_unit hl hA) xs hxs hd
    (fun i => iota_range k o _ 0 (by
      show mk2 (fun j => (y i j G.c : Matrix (Fin n) (Fin n) X)) 0 = _
      simp only [hy2, ZeroMemClass.coe_zero])) b ?_ ?_ ?_).imp fun ξ hξ c hB => ?main
  case main =>
    obtain ⟨Ψ, h1, h2, h3, h4⟩ := hξ c hB
    have lcΨ : IsLocallyConstant Ψ := (IsLocallyConstant.iff_continuous _).2 h1.1
    have h5 : ∀ g : G.G₀, ∃ Z, ((Ψ g : W2 n x.A X k.g x.a) : Matrix (Fin n) (Fin n) (DD X k.g)) =
        mk2 (fun j => ∑ i, c i • z i j g) Z := by
      intro g
      obtain ⟨m', hm'⟩ := h3 g
      have e1 : (Ψ g : W2 n x.A X k.g x.a) = ∑ i, c i • xs i g + iota k o m' := by
        rw [hm']; exact (add_sub_cancel _ _).symm
      rw [e1, Submodule.coe_add, Submodule.coe_sum, iota_val]
      simp only [Submodule.coe_smul, xs, sec, hy3]
      rw [sum_smul_block_matrix, epsPrimeEtaMatrix_add]
      simp only [add_zero]
      exact ⟨_, rfl⟩
    refine ⟨fun g => (Ψ g : W2 n x.A X k.g x.a), ⟨fun g => (Ψ g).2, fun a b => ?_, fun g g' => ?_, fun g => ?_,
      ?_, fun v => ?_⟩, fun j γ a b => ?_⟩
    · exact fun s => (lcΨ.comp_continuous continuous_subtype_val).comp fun Z : W2 n x.A X k.g x.a =>
        Ideal.Quotient.mk _ ((Z : Matrix (Fin n) (Fin n) (DD X k.g)) a b)
    · exact (congrArg Subtype.val (h1.2 g g')).trans (congrArg (_ + ·) (ha g _))
    · simpa only [MonoidHom.one_apply, map_one, one_smul] using
        ((polZ l G.frame x.A _ n _ _ _ rep had).2 Ψ ⟨lcΨ, h1.2⟩ h2).1 g
    · rintro u _ ⟨g, hg, rfl⟩
      obtain ⟨m', hm'⟩ := h4 (.inr u)
      have e1 : (Ψ (G.φu u g) : W2 n x.A X k.g x.a) - ∑ i, c i • bU i u g -
        (rep (G.φu u g) (iota k o m') - iota k o m') = 0 := hm' g hg
      simp only [hJ u g hg, fun i => hb2 i u g hg, smul_zero, Finset.sum_const_zero, sub_self, sub_zero] at e1
      exact congrArg Subtype.val e1
    · obtain ⟨m', hm'⟩ := h4 (.inl v)
      refine ⟨(∑ i, c i • Ys i v + iota k o m' : W2 n x.A X k.g x.a), Subtype.prop _, fun g => ?_⟩
      have e1 : (Ψ (G.φ v g) : W2 n x.A X k.g x.a) - ∑ i, c i • (rep (G.φ v g) (Ys i v) - Ys i v) -
        (rep (G.φ v g) (iota k o m') - iota k o m') ∈ triN k v := hm' g trivial
      generalize hE : (Ψ (G.φ v g) : W2 n x.A X k.g x.a) - ∑ i, c i • (rep (G.φ v g) (Ys i v) - Ys i v) -
        (rep (G.φ v g) (iota k o m') - iota k o m') = E at e1
      have e2 : ((Ψ (G.φ v g) : W2 n x.A X k.g x.a) : Matrix (Fin n) (Fin n) (DD X k.g)) -
          dY G.frame (fun g => k.ρ1 X (h.p₀ g)) (∑ i, c i • Ys i v + iota k o m' : W2 n x.A X k.g x.a) (G.φ v g) = E := by
        rw [dY, ← ha, ← Submodule.coe_sub, ← Submodule.coe_sub, ← hE]
        congr 1
        simp only [map_add, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
        abel
      show (∀ i j, j < i → (k.wi1 X v * (((Ψ (G.φ v g) : W2 n x.A X k.g x.a) : Matrix (Fin n) (Fin n) (DD X k.g)) - _) *
        k.w1 X v) i j = 0) ∧ (_ → ∀ i, (k.wi1 X v * (((Ψ (G.φ v g) : W2 n x.A X k.g x.a) :
          Matrix (Fin n) (Fin n) (DD X k.g)) - _) * k.w1 X v) i i = 0)
      erw [e2]
      refine ⟨(triN_iff k v E).1 e1, fun hg i => ?_⟩
      obtain ⟨m2, hm2⟩ := h3 (G.φ v g)
      have e3 : E = ∑ i, c i • (xs i (G.φ v g) - (rep (G.φ v g) (Ys i v) - Ys i v)) +
          iota k o (m2 - (D.M.ρ (G.φ v g) m' - m')) := by
        rw [← hE, map_sub, map_sub, he, hm2]
        simp only [smul_sub, Finset.sum_sub_distrib]
        abel
      choose Zv hZv using fun i => hV i v g
      have e4 := congrArg Subtype.val e3
      rw [Submodule.coe_add, Submodule.coe_sum, iota_val] at e4
      simp only [Submodule.coe_smul, hZv] at e4
      rw [sum_smul_block_matrix, epsPrimeEtaMatrix_add] at e4
      exact diag0 k v E i e4 fun j => sum_diag c _ _ _ i fun s => (hY2 s j v g).2 hg i
    · obtain ⟨Z, e1⟩ := h5 γ
      beta_reduce
      rw [e1]
      rfl
  · rintro (v | u)
    · intro (g : L.Gv v) Z hZ
      exact triN_conj k v g Z _ hZ ((ha (G.φ v g) Z).trans
        (congrArg₂ (fun s t => k.ρ1 X s * (Z : W2 n x.A X k.g x.a).1 * k.ρ1 X t) (hφ v g)
          ((congrArg h.p₀ ((G.φ v).map_inv g).symm).trans (hφ v _))))
    · intro g Z hZ
      rw [(Submodule.mem_bot _).1 hZ, map_zero]
      exact zero_mem _
  · rintro (v | u) m'
    · exact kerV' k o v m'
    · exact (map_eq_zero_iff _ (o.kerU u)).trans
        ((map_eq_zero_iff _ (iota_inj k o)).symm.trans (Submodule.mem_bot _).symm)
  · rintro i (v | u)
    · exact (hcont.comp ((continuous_subtype_val.comp (G.φ_cont v)).prodMk continuous_const)).sub continuous_const
    · exact (hb1 i u).1
  · rintro i (v | u)
    · intro (g : L.Gv v) (g' : L.Gv v)
      show rep (G.φ v (g * g')) (Ys i v) - Ys i v = rep (G.φ v g) (Ys i v) - Ys i v +
        rep (G.φ v g) (rep (G.φ v g') (Ys i v) - Ys i v)
      rw [map_mul, Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub]
      abel
    · exact (hb1 i u).2
  · rintro i (v | u)
    · intro (g : L.Gv v)
      obtain ⟨Z, e1⟩ := hV i v g
      exact fixV k o v _ e1 fun j => (hY2 i j v g).1
    · intro (g : L.Gu u)
      obtain ⟨m', hm'⟩ := hb3 i u g
      exact ⟨m', (Submodule.mem_bot _).2 (sub_eq_zero.2 hm'.symm)⟩
end UpperTheory.V.Pa.B2
