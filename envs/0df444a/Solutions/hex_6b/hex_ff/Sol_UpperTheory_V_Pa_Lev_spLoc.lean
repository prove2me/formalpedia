-- Prove2me | solution 1 for UpperTheory.V.Pa.Lev.spLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:01.821667+00:00
-- url     : https://prove2.me/submissions/3af5a885-573d-45f4-aecf-dea1095ec47b

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_da.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MSpBasis
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LocFactor
import Definitions.hex_c2.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TnAlgMapSmulMem
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_46.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpRoots
import Definitions.hex_81.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_SpLocIdem
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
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
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_a9.hex_b4.Thm_GlobalTheory_UnitaryHeckeBaseChange_eq_of_le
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
import Theorems.hex_25.hex_d7.Thm_GlobalTheory_one_sub_mem_iff_notMem_of_isIdempotentElem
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_5f.hex_60.Thm_UpperTheory_V_Alg_co_ev
import Theorems.hex_ab.hex_a6.Thm_UpperTheory_V_Alg_co_mvps
import Theorems.hex_55.hex_6e.Thm_UpperTheory_V_Alg_co_quot
import Theorems.hex_7e.hex_22.Thm_UpperTheory_V_AlgebraTools_MSplitAlg_hom_ext
import Theorems.hex_cc.hex_05.Thm_UpperTheory_V_AlgebraTools_MSplitAlg_lift_root
import Theorems.hex_b7.hex_17.Thm_UpperTheory_V_AlgebraTools_MSplitAlg_prod_root
import Theorems.hex_09.hex_f6.Thm_UpperTheory_V_AlgebraTools_SplitAlg_hom_ext
import Theorems.hex_e8.hex_3d.Thm_UpperTheory_V_AlgebraTools_SplitAlg_lift_root
import Theorems.hex_07.hex_21.Thm_UpperTheory_V_AlgebraTools_SplitAlg_prod_root
import Theorems.hex_79.hex_a9.Thm_UpperTheory_V_AlgebraTools_ULim_mk_surjective
import Theorems.hex_b8.hex_1b.Thm_UpperTheory_V_AlgebraTools_local_factor
import Theorems.hex_2a.hex_db.Thm_UpperTheory_V_AlgebraTools_mSplitAlg_basis
import Theorems.hex_9a.hex_fe.Thm_UpperTheory_V_AlgebraTools_mem_topNil_iff_exists
import Theorems.hex_a8.hex_3b.Thm_UpperTheory_V_AlgebraTools_topNil_eq_idem
import Theorems.hex_1e.hex_95.Thm_UpperTheory_V_Pa_Core_spRoots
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
private theorem spLoc_pow {Λ B M : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [Algebra Λ B] [AddCommGroup M] [Module B M] [Module Λ M] [IsScalarTower Λ B M]
    [Module.Finite Λ M] (k : ℕ) :
    ∃ s : ℕ, maximalIdeal B ^ s ≤ Module.annihilator B M ⊔ (maximalIdeal Λ ^ k).map (algebraMap Λ B) := by
  classical
  set J := Module.annihilator B M ⊔ (maximalIdeal Λ ^ k).map (algebraMap Λ B) with hJ
  have hmax : ∀ p : Ideal B, p.IsPrime → J ≤ p → p.IsMaximal := by
    intro p hp hJp
    haveI : Algebra.IsIntegral Λ (B ⧸ p) := by
      constructor
      intro x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨f, hf, hf0⟩ := LinearMap.exists_monic_and_aeval_eq_zero Λ (Algebra.lsmul Λ Λ M b)
      have hmem : Polynomial.aeval b f ∈ Module.annihilator B M := by
        rw [Module.mem_annihilator]
        intro m
        have hm := congrArg (fun φ : Module.End Λ M => φ m) hf0
        simpa [Polynomial.aeval_algHom_apply] using hm
      refine ⟨f, hf, ?_⟩
      have hq := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ Λ p) b f
      rw [Ideal.Quotient.mkₐ_eq_mk] at hq
      rw [← Polynomial.aeval_def, hq, Ideal.Quotient.eq_zero_iff_mem]
      exact hJp (le_sup_left (a := Module.annihilator B M) hmem)
    have hle : maximalIdeal Λ ≤ (⊥ : Ideal (B ⧸ p)).comap (algebraMap Λ (B ⧸ p)) := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot, IsScalarTower.algebraMap_apply Λ B (B ⧸ p),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
      apply hp.mem_of_pow_mem k
      rw [← map_pow]
      exact hJp (le_sup_right (a := Module.annihilator B M)
        (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hx k)))
    have hcomap : ((⊥ : Ideal (B ⧸ p)).comap (algebraMap Λ (B ⧸ p))).IsMaximal := by
      have hne : (⊥ : Ideal (B ⧸ p)).comap (algebraMap Λ (B ⧸ p)) ≠ ⊤ :=
        (Ideal.comap_isPrime (algebraMap Λ (B ⧸ p)) (⊥ : Ideal (B ⧸ p))).ne_top
      rw [← (IsLocalRing.maximalIdeal.isMaximal Λ).eq_of_le hne hle]
      exact IsLocalRing.maximalIdeal.isMaximal Λ
    have hbot : (⊥ : Ideal (B ⧸ p)).IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hcomap
    have hK := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective (K := ⊥)
    rwa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hK
  have hrad : maximalIdeal B ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro p ⟨hJp, hp⟩
    exact le_of_eq (IsLocalRing.eq_maximalIdeal (hmax p hp hJp)).symm
  exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
private theorem spLoc_top {Λ B M : Type} (A : Type) [CommRing Λ] [IsLocalRing Λ] [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [Algebra Λ B] [AddCommGroup M] [Module B M] [Module Λ M] [IsScalarTower Λ B M]
    [Module.Finite Λ M] [AddCommGroup A] [Module B A] (k : ℕ) :
    ∃ s : ℕ, (maximalIdeal B ^ s • ⊤ : Submodule B (A ⊗[B] M)) ≤
      (maximalIdeal Λ ^ k).map (algebraMap Λ B) • ⊤ := by
  obtain ⟨s, hs⟩ := spLoc_pow (Λ := Λ) (B := B) (M := M) k
  refine ⟨s, (Submodule.smul_mono_left hs).trans ?_⟩
  rw [Submodule.sup_smul]
  refine sup_le ?_ le_rfl
  rw [Submodule.smul_le]
  intro r hr x hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, Module.mem_annihilator.1 hr m,
      TensorProduct.tmul_zero]
    exact zero_mem _
  | add x y hx hy =>
    rw [smul_add]
    exact add_mem hx hy
private theorem spLoc_idem {A : Type} [CommRing A] {e e' : A} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (h : ∀ n : Ideal A, n.IsMaximal → (e ∉ n ↔ e' ∉ n)) : e = e' := by
  have key : ∀ {a b : A}, IsIdempotentElem a → IsIdempotentElem b →
      (∀ n : Ideal A, n.IsMaximal → a ∉ n → b ∉ n) → a * (1 - b) = 0 := by
    intro a b ha hb hab
    have hx : IsIdempotentElem (a * (1 - b)) := ha.mul hb.one_sub
    have hmem : ∀ n : Ideal A, n.IsMaximal → a * (1 - b) ∈ n := by
      intro n hn
      by_cases han : a ∈ n
      · exact n.mul_mem_right _ han
      · exact n.mul_mem_left _
          ((GlobalTheory.one_sub_mem_iff_notMem_of_isIdempotentElem hb n).2 (hab n hn han))
    have hu : IsUnit (1 - a * (1 - b)) := by
      by_contra hu
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {1 - a * (1 - b)})
        (by rwa [Ne, Ideal.span_singleton_eq_top])
      have h1 : 1 - a * (1 - b) ∈ m := hle (Ideal.subset_span rfl)
      have h2 := hmem m hm
      exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.add_mem h1 h2))
    have hz : (1 - a * (1 - b)) * (a * (1 - b)) = 0 := by
      rw [sub_mul, one_mul, hx.eq, sub_self]
    exact (hu.mul_right_eq_zero).1 hz
  have h1 := key he he' (fun n hn => (h n hn).1)
  have h2 := key he' he (fun n hn => (h n hn).2)
  linear_combination h1 - h2
private theorem spLoc_desc {R L : Type} [CommRing R] [CommRing L] [Algebra R L] {q n : ℕ}
    (P : Fin q → Polynomial R) (ut : Fin q → Fin n → R) (a : Fin q → Fin n → L)
    (ha : ∀ j, ∏ i, (Polynomial.X - Polynomial.C (a j i)) = (P j).map (algebraMap R L))
    (F : MvPowerSeries (Fin q × Fin n) R →ₐ[R] L)
    (hX : ∀ p, F (MvPowerSeries.X p) = a p.1 p.2 - algebraMap R L (ut p.1 p.2)) :
    ∃ F' : Sp P ut →ₐ[R] L, ∀ z, F' (Sp.mk P ut z) = F z := by
  have hC : ∀ r : R, F (MvPowerSeries.C r) = algebraMap R L r := fun r => F.commutes r
  have hle : spIdeal P ut ≤ RingHom.ker F := by
    rw [spIdeal, Ideal.span_le]
    rintro z ⟨j, k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change (F : MvPowerSeries (Fin q × Fin n) R →+* L) _ = 0
    have hcomp : (F : MvPowerSeries (Fin q × Fin n) R →+* L).comp MvPowerSeries.C =
        algebraMap R L := RingHom.ext hC
    rw [← Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_map,
      hcomp, ← ha j]
    simp [hC, hX]
  exact ⟨Ideal.Quotient.liftₐ (spIdeal P ut) F (fun z hz => hle hz), fun z => rfl⟩
private theorem spLoc_map {R L : Type} [CommRing R] [CommRing L] [Algebra R L] {q n : ℕ}
    (P : Fin q → Polynomial R) (ι : MSplitAlg P n →ₐ[R] L) (j : Fin q) :
    ∏ i, (Polynomial.X - Polynomial.C (ι (MSplitAlg.root P n j i))) = (P j).map (algebraMap R L) := by
  have h := congrArg (Polynomial.map (ι : MSplitAlg P n →+* L)) (MSplitAlg.prod_root P n j)
  rw [Polynomial.map_map, AlgHom.comp_algebraMap] at h
  rw [← h, Polynomial.map_prod]
  simp
private theorem spLoc_res {R : Type} [CommRing R] {q n : ℕ}
    (P : Fin q → Polynomial R) (ut : Fin q → Fin n → R) (m : Ideal (MSplitAlg P n))
    (h : ∀ j i, MSplitAlg.root P n j i - algebraMap R _ (ut j i) ∈ m) (x : MSplitAlg P n) :
    ∃ r : R, x - algebraMap R _ r ∈ m := by
  let S : Subalgebra R (MSplitAlg P n) :=
    (⊥ : Subalgebra R (MSplitAlg P n ⧸ m)).comap (Ideal.Quotient.mkₐ R m)
  have hS : ∀ y, y ∈ S ↔ ∃ r : R, y - algebraMap R _ r ∈ m := by
    intro y
    simp only [S, Subalgebra.mem_comap, Algebra.mem_bot, Set.mem_range, Ideal.Quotient.mkₐ_eq_mk]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, Ideal.Quotient.eq.1 (by rw [Ideal.Quotient.mk_algebraMap, hr])⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, by rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq.2 hr]⟩
  have hroot : ∀ j i, MSplitAlg.root P n j i ∈ S := fun j i => (hS _).2 ⟨ut j i, h j i⟩
  let a : Fin q → Fin n → S := fun j i => ⟨_, hroot j i⟩
  have ha : ∀ j, ∏ i, (Polynomial.X - Polynomial.C (a j i)) = (P j).map (algebraMap R S) := by
    intro j
    apply Polynomial.map_injective (S.val : S →+* MSplitAlg P n) Subtype.val_injective
    rw [Polynomial.map_map, AlgHom.comp_algebraMap, Polynomial.map_prod,
      ← MSplitAlg.prod_root P n j]
    simp [a]
  have hid : S.val.comp (MSplitAlg.lift P n a ha) = AlgHom.id R _ :=
    MSplitAlg.hom_ext P n (fun j i => by simp [MSplitAlg.lift_root, a])
  have hx : x ∈ S := by
    have hx' := congrArg (fun f : MSplitAlg P n →ₐ[R] MSplitAlg P n => f x) hid
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hx'
    rw [← hx']
    exact (MSplitAlg.lift P n a ha x).2
  exact (hS x).1 hx
private theorem spLoc_le {R : Type} [CommRing R] [IsLocalRing R] {q n : ℕ}
    (P : Fin q → Polynomial R) (ut : Fin q → Fin n → R) (m m' : Ideal (MSplitAlg P n)) (hm : m ≠ ⊤)
    (h : ∀ j i, MSplitAlg.root P n j i - algebraMap R _ (ut j i) ∈ m)
    (h' : ∀ j i, MSplitAlg.root P n j i - algebraMap R _ (ut j i) ∈ m')
    (hR : ∀ r ∈ maximalIdeal R, algebraMap R _ r ∈ m') : m ≤ m' := by
  intro x hx
  obtain ⟨r, hr⟩ := spLoc_res P ut (m ⊓ m') (fun j i => ⟨h j i, h' j i⟩) x
  have hrm : algebraMap R _ r ∈ m := by
    have h1 := m.sub_mem hx hr.1
    simpa using h1
  have hrR : r ∈ maximalIdeal R := by
    by_contra hr'
    have hu : IsUnit r := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hr'
    exact hm (Ideal.eq_top_of_isUnit_mem m hrm (hu.map _))
  have h2 := m'.add_mem hr.2 (hR r hrR)
  simpa using h2
private theorem spLoc_co (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] : IsCO R R := by
  refine { complete := inferInstance, isLocalHom := ?_, res_surj := fun x => ⟨x, by simp⟩ }
  rw [Algebra.algebraMap_self]
  infer_instance
private theorem spLoc_alg (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (q n : ℕ) (P : Fin q → Polynomial R) (ut : Fin q → Fin n → R)
    [Module.Finite R (MSplitAlg P n)] (ψ : MSplitAlg P n →ₐ[R] Sp P ut)
    (hψ : ∀ j i, ψ (MSplitAlg.root P n j i) = Sp.u P ut j i) :
    Function.Surjective ψ ∧ ∃ e : MSplitAlg P n, IsIdempotentElem e ∧ RingHom.ker ψ = Ideal.span {1 - e} ∧
      ∀ m : Ideal (MSplitAlg P n), m.IsMaximal →
        (e ∉ m ↔ ∀ p : Fin q × Fin n, MSplitAlg.root P n p.1 p.2 - algebraMap R _ (ut p.1 p.2) ∈ m) := by
  classical
  let t : Fin q × Fin n → MSplitAlg P n :=
    fun p => MSplitAlg.root P n p.1 p.2 - algebraMap R _ (ut p.1 p.2)
  haveI hRco : IsCO R R := spLoc_co R
  haveI hMco : IsCO R (MvPowerSeries (Fin q × Fin n) R) := co_mvps R R (Fin q × Fin n)
  have hmk : Function.Surjective (Sp.mk P ut) := Ideal.Quotient.mkₐ_surjective R _
  have hψt : ∀ p, ψ (t p) = Sp.mk P ut (MvPowerSeries.X p) := by
    intro p
    simp only [t, map_sub, AlgHom.commutes, hψ]
    exact (Core.spRoots R q n P ut p.1).2 p.2
  have key : ∀ (N : Ideal (MSplitAlg P n)) [N.IsMaximal], (∀ p, t p ∈ N) →
      ∃ F' : Sp P ut →ₐ[R] Localization.AtPrime N,
        ∀ x, F' (ψ x) = algebraMap (MSplitAlg P n) (Localization.AtPrime N) x := by
    intro N hN htN
    obtain ⟨hsurj, hfin, hloc, hcompl, -, -, -⟩ := local_factor R (MSplitAlg P n) N
    have hmemL : ∀ y ∈ N, algebraMap (MSplitAlg P n) (Localization.AtPrime N) y ∈
        maximalIdeal (Localization.AtPrime N) := by
      intro y hy
      have h := Localization.AtPrime.comap_maximalIdeal (I := N)
      rw [← h] at hy
      exact hy
    haveI : IsNoetherian (Localization.AtPrime N) (Localization.AtPrime N) :=
      isNoetherian_of_tower R inferInstance
    haveI hLco : IsCO R (Localization.AtPrime N) := by
      refine { complete := hcompl, isLocalHom := hloc, res_surj := ?_ }
      intro x
      obtain ⟨y, rfl⟩ := hsurj x
      obtain ⟨r, hr⟩ := spLoc_res P ut N (fun j i => htN (j, i)) y
      refine ⟨r, ?_⟩
      have h := hmemL _ hr
      rwa [map_sub, ← IsScalarTower.algebraMap_apply] at h
    obtain ⟨F, ⟨hFC, hFX⟩, -⟩ := co_ev R R (Localization.AtPrime N) (Fin q × Fin n)
      (Algebra.ofId R _) (fun p => algebraMap _ _ (t p)) (fun p => hmemL _ (htN p))
    obtain ⟨F', hF'⟩ := spLoc_desc P ut
      (fun j i => algebraMap (MSplitAlg P n) (Localization.AtPrime N) (MSplitAlg.root P n j i))
      (fun j => spLoc_map P (IsScalarTower.toAlgHom R (MSplitAlg P n) (Localization.AtPrime N)) j) F
      (fun p => by
        rw [hFX]
        simp only [t, map_sub]
        rw [← IsScalarTower.algebraMap_apply])
    refine ⟨F', fun x => ?_⟩
    have h := MSplitAlg.hom_ext P n (f := F'.comp ψ)
      (g := IsScalarTower.toAlgHom R (MSplitAlg P n) (Localization.AtPrime N)) (fun j i => by
        have hu : Sp.u P ut j i = algebraMap R _ (ut j i) + Sp.mk P ut (MvPowerSeries.X (j, i)) := by
          rw [← (Core.spRoots R q n P ut j).2 i]
          ring
        rw [AlgHom.comp_apply, hψ, hu, map_add, AlgHom.commutes, hF', hFX]
        simp only [t, map_sub, IsScalarTower.toAlgHom_apply]
        rw [← IsScalarTower.algebraMap_apply]
        ring)
    simpa using DFunLike.congr_fun h x
  by_cases hnt : Nontrivial (Sp P ut)
  · haveI := hnt
    haveI hSco : IsCO R (Sp P ut) :=
      co_quot R (MvPowerSeries (Fin q × Fin n) R) (Sp P ut) (Sp.mk P ut) hmk
    haveI : IsLocalHom (algebraMap R (Sp P ut)) := hSco.isLocalHom
    have hXmax : ∀ p, Sp.mk P ut (MvPowerSeries.X p) ∈ maximalIdeal (Sp P ut) := by
      intro p
      rw [← res_eq_zero_iff R, res_map, res_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
      simp
    let N : Ideal (MSplitAlg P n) := (maximalIdeal (Sp P ut)).comap ψ
    haveI hNprime : N.IsPrime := Ideal.comap_isPrime _ _
    have hNR : N.comap (algebraMap R (MSplitAlg P n)) = maximalIdeal R := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes, ← Ideal.mem_comap,
        IsLocalRing.maximalIdeal_comap]
    haveI hNmax : N.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap N
        (by rw [hNR]; exact IsLocalRing.maximalIdeal.isMaximal R)
    have htN : ∀ p, t p ∈ N := fun p => by
      rw [Ideal.mem_comap, hψt]
      exact hXmax p
    obtain ⟨F', hF'⟩ := key N htN
    obtain ⟨hsurj, -, -, -, -, ⟨e, he, hen, hker⟩, huniv⟩ := local_factor R (MSplitAlg P n) N
    obtain ⟨g, hg⟩ := huniv (Sp P ut) (ψ : MSplitAlg P n →+* Sp P ut) rfl
    have hgx : ∀ x, g (algebraMap _ (Localization.AtPrime N) x) = ψ x := fun x => by
      simpa using DFunLike.congr_fun hg x
    let G : MvPowerSeries (Fin q × Fin n) R →ₐ[R] Sp P ut :=
      ⟨(g.comp (F' : Sp P ut →+* Localization.AtPrime N)).comp
        (Sp.mk P ut : MvPowerSeries (Fin q × Fin n) R →+* Sp P ut), fun r => by
          change g (F' (Sp.mk P ut (algebraMap R _ r))) = algebraMap R _ r
          rw [AlgHom.commutes, AlgHom.commutes,
            IsScalarTower.algebraMap_apply R (MSplitAlg P n) (Localization.AtPrime N), hgx,
            AlgHom.commutes]⟩
    obtain ⟨F0, -, huniq⟩ := co_ev R R (Sp P ut) (Fin q × Fin n) (Algebra.ofId R (Sp P ut))
      (fun p => Sp.mk P ut (MvPowerSeries.X p)) hXmax
    have h1 := huniq G ⟨fun x => G.commutes x, fun p => by
      change g (F' (Sp.mk P ut (MvPowerSeries.X p))) = _
      rw [← hψt, hF', hgx, hψt]⟩
    have h2 := huniq (Sp.mk P ut) ⟨fun x => (Sp.mk P ut).commutes x, fun p => rfl⟩
    have hG : G = Sp.mk P ut := h1.trans h2.symm
    have hsurjψ : Function.Surjective ψ := by
      intro y
      obtain ⟨z, rfl⟩ := hmk y
      obtain ⟨w, hw⟩ := hsurj (F' (Sp.mk P ut z))
      refine ⟨w, ?_⟩
      rw [← hgx, hw]
      exact DFunLike.congr_fun hG z
    have hkerψ : RingHom.ker ψ =
        RingHom.ker (algebraMap (MSplitAlg P n) (Localization.AtPrime N)) := by
      ext x
      simp only [RingHom.mem_ker]
      constructor
      · intro hx
        rw [← hF', hx, map_zero]
      · intro hx
        rw [← hgx, hx, map_zero]
    refine ⟨hsurjψ, e, he, hkerψ.trans hker, fun m hm => ?_⟩
    rw [hen m hm]
    constructor
    · rintro rfl
      exact fun p => htN p
    · intro hmt
      have hle := spLoc_le P ut m N hm.ne_top (fun j i => hmt (j, i)) (fun j i => htN (j, i))
        (fun r hr => by rw [← Ideal.mem_comap, hNR]; exact hr)
      exact hm.eq_of_le hNmax.ne_top hle
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨fun y => ⟨0, Subsingleton.elim _ _⟩, 0, IsIdempotentElem.zero, ?_, fun m hm => ?_⟩
    · rw [sub_zero, Ideal.span_singleton_one, eq_top_iff]
      intro x _
      rw [RingHom.mem_ker]
      exact Subsingleton.elim _ _
    · simp only [Submodule.zero_mem, not_true_eq_false, false_iff]
      intro hmt
      haveI := hm
      obtain ⟨F', -⟩ := key m hmt
      have h01 : (1 : Localization.AtPrime m) = 0 := by
        rw [← map_one F', ← map_zero F', Subsingleton.elim (1 : Sp P ut) 0]
      exact one_ne_zero h01
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Pa.Lev
theorem _root_.solution :
    ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] (B M : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Algebra Λ B] [IsLocalHom (algebraMap Λ B)] [AddCommGroup M] [Module B M] [Module Λ M] [IsScalarTower Λ B M] [Module.Finite Λ M] (q n : ℕ) (P : Fin q → Polynomial B) (ut : Fin q → Fin n → B), (∀ j, (P j).Monic) → (∀ j, (P j).natDegree = n) → ∃ π : MSplitAlg P n →ₐ[B] Sp P ut, (∀ j i, π (MSplitAlg.root P n j i) = Sp.u P ut j i) ∧ Function.Surjective π ∧ ∃ e : MSplitAlg P n, IsIdempotentElem e ∧ RingHom.ker π = Ideal.span {1 - e} ∧ ∀ z : MSplitAlg P n ⊗[B] M, e • z = z ↔ ∀ j i (k : ℕ), ∃ d : ℕ, (MSplitAlg.root P n j i - algebraMap B _ (ut j i)) ^ d • z ∈ ((maximalIdeal Λ ^ k).map (algebraMap Λ B) • ⊤ : Submodule B (MSplitAlg P n ⊗[B] M)) := by
  intro Λ _ _ _ _ B M _ _ _ _ _ _ _ _ _ _ _ q n P ut hmon hdeg
  classical
  obtain ⟨b, -⟩ := mSplitAlg_basis (Fin q) n B P hmon hdeg
  haveI : Module.Finite B (MSplitAlg P n) := Module.Finite.of_basis b
  let π : MSplitAlg P n →ₐ[B] Sp P ut :=
    MSplitAlg.lift P n (Sp.u P ut) (fun j => (Core.spRoots B q n P ut j).1)
  have hπ : ∀ j i, π (MSplitAlg.root P n j i) = Sp.u P ut j i :=
    fun j i => MSplitAlg.lift_root _ _ _ _ j i
  obtain ⟨hsurj, e, he, hker, hem⟩ := spLoc_alg B q n P ut π hπ
  refine ⟨π, hπ, hsurj, e, he, hker, ?_⟩
  let t : Fin q × Fin n → MSplitAlg P n :=
    fun p => MSplitAlg.root P n p.1 p.2 - algebraMap B _ (ut p.1 p.2)
  haveI : Module.Finite B M := Module.Finite.of_restrictScalars_finite Λ B M
  obtain ⟨e', he', hem', htop⟩ := topNil_eq_idem B (MSplitAlg P n) (Fin q × Fin n) t
  have hee : e = e' := spLoc_idem he he' (fun m hm => (hem m hm).trans (hem' m hm).symm)
  subst hee
  have hT : ∀ p (r : ℕ) (x : MSplitAlg P n ⊗[B] M),
      ((Algebra.lsmul B B (MSplitAlg P n ⊗[B] M) (t p)) ^ r) x = t p ^ r • x := by
    intro p r x
    rw [← map_pow]
    rfl
  intro z
  rw [← htop (MSplitAlg P n ⊗[B] M) z, mem_topNil_iff_exists]
  constructor
  · intro h j i k
    obtain ⟨s, hs⟩ := spLoc_top (Λ := Λ) (B := B) (M := M) (MSplitAlg P n) k
    obtain ⟨r, hr⟩ := h (j, i) s
    rw [hT] at hr
    exact ⟨r, hs hr⟩
  · intro h p j
    obtain ⟨d, hd⟩ := h p.1 p.2 j
    refine ⟨d, ?_⟩
    rw [hT]
    have hle : (maximalIdeal Λ ^ j).map (algebraMap Λ B) ≤ maximalIdeal B ^ j := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le _) j
    exact Submodule.smul_mono_left hle hd
end UpperTheory.V.Pa.Lev
