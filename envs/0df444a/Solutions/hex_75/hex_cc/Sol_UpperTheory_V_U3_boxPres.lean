-- Prove2me | solution 1 for UpperTheory.V.U3.boxPres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:44.784429+00:00
-- url     : https://prove2.me/submissions/bc282824-eb06-4a7d-8dec-5fbabb92f4fc

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_69.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxAbs
import Definitions.hex_ec.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxCount
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_06.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatLoc
import Definitions.hex_1c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_FinrankKerAdRepComplexConjSubOneEqBoxDef
import Definitions.hex_cb.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NotPrimeDvdRelIndexKerInducedUnitaryRep
import Definitions.hex_21.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsGaloisCyclotomicNegOneTrivialOnEtaPsi
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsFinitePlaceSetFactoringThroughGS
import Definitions.hex_15.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_InertiaLeNormalIffKerLeAndInertiaLe
import Definitions.hex_de.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDecompositionFieldFrobeniusData
import Definitions.hex_4e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GaloisGroupPhiCondition
import Definitions.hex_f8.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KillLoc
import Definitions.hex_a7.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLocallyConstantDOneEqCocycleOfTameInertia
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_d0.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxPresOf
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_16.hex_77.Thm_Formalism_HC_D7_d4
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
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
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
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
import Theorems.hex_5d.hex_2f.Thm_P2M_Formalism_MainNotions_N_Br___cont_43903f940a18
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_61.hex_15.Thm_P2M_UpperTheory_V_abelian__dvr_finite_d78b2db94687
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
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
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
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_b1.hex_12.Thm_UpperTheory_V_Alg_exists_locallyConstant_dOne_eq_cocycle_of_tame_inertia
import Theorems.hex_e3.hex_37.Thm_UpperTheory_V_Alg_kill_loc
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a6.hex_51.Thm_UpperTheory_V_U3_baseLift_map_residue
import Theorems.hex_59.hex_9c.Thm_UpperTheory_V_U3_boxPres_abs
import Theorems.hex_25.hex_1a.Thm_UpperTheory_V_U3_box_count
import Theorems.hex_c9.hex_fb.Thm_UpperTheory_V_U3_dat_facts
import Theorems.hex_b9.hex_0d.Thm_UpperTheory_V_U3_dat_loc
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_15.hex_b2.Thm_UpperTheory_exists_decompositionField_frobenius_data
import Theorems.hex_92.hex_08.Thm_UpperTheory_exists_finite_place_set_factoring_through_GS
import Theorems.hex_64.hex_3b.Thm_UpperTheory_exists_galois_cyclotomic_neg_one_trivial_on_eta_psi
import Theorems.hex_a1.hex_61.Thm_UpperTheory_finrank_ker_adRep_complexConj_sub_one_eq_boxDef
import Theorems.hex_1e.hex_0a.Thm_UpperTheory_galois_group_phi_condition
import Theorems.hex_0d.hex_7a.Thm_UpperTheory_inertia_le_normal_iff_ker_le_and_inertia_le
import Theorems.hex_46.hex_47.Thm_UpperTheory_not_prime_dvd_relIndex_ker_inducedUnitaryRep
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
section SlopeTestRemainingChoices
variable {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ] (η : Γ →* ℤˣ) (Ψ : Γ →* Oˣ)
private theorem adBar_eq_one (j : ℤ) {g : Γ} (h : rbar O η Ψ g = 1) : adBar O η Ψ j g = 1 := by
  refine LinearMap.ext fun Y => Subtype.ext ?_
  show emb (rbar O η Ψ g) * Y.1 * emb (rbar O η Ψ g⁻¹) = Y.1
  rw [map_inv, h, inv_one, map_one, one_mul, mul_one]
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
omit [IsTopologicalGroup Γ] in
private theorem rbar_open (hη : IsLocallyConstant η) (hΨ : IsLocallyConstant (barChar O Ψ)) :
    IsOpen ((rbar O η Ψ).ker : Set Γ) :=
  ((hη.prodMk hΨ).comp fun p => (⟨tor _ p.2, p.1⟩ : GG 3 (ResidueField O))).isOpen_fiber 1
private theorem adBar_open (hη : IsLocallyConstant η) (hΨ : IsLocallyConstant (barChar O Ψ)) (j : ℤ) :
    IsOpen ((adBar O η Ψ j).ker : Set Γ) :=
  Subgroup.isOpen_mono (fun _ hg => adBar_eq_one η Ψ j hg) (rbar_open η Ψ hη hΨ)
private theorem locCond (l : ℕ) [Fact l.Prime] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CharP (ResidueField O) l] (h2 : IsUnit (2 : O)) [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] [T2Space Γ] (hη : IsLocallyConstant η) (hΨ : IsLocallyConstant (barChar O Ψ))
    (hΨ' : ∀ j : ℤ, AdicCont (maximalIdeal O) fun g => ((Ψ g ^ j : Oˣ) : O)) (I N : Subgroup Γ) [I.Normal] [N.Normal]
    (hI : IsClosed (I : Set Γ)) (hN : IsClosed (N : Set Γ)) (hNI : N ≤ I) (h0 : ∀ n ∈ N, r0 η Ψ n = 1)
    (hi : ¬ l ∣ N.relIndex I) (hf : ∃ fr : Γ, (I ⊔ Subgroup.zpowers fr).topologicalClosure = ⊤)
    (hU : ∀ n : ℕ, ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ I ≤ U ∧ U.index = l ^ n) :
    (form6 O).IsLocCond (emb.comp (r0 η Ψ)) N (killCond (emb.comp (rbar O η Ψ)) N) :=
  kill_loc O _ ℤ wt6 (form6 O) h2 Γ _ ((baseLift O η Ψ hΨ').toLift hη) (blockPairingForm_normalises_baseLift O η (barChar O Ψ))
    (blockPairingForm_normalises_baseLift O η Ψ) N (fun n hn => by
      show emb (r0 η Ψ n) = 1
      rw [h0 n hn, map_one])
    fun j => exists_locallyConstant_dOne_eq_cocycle_of_tame_inertia l _ Γ _ (adBar O η Ψ j) (adBar_open η Ψ hη hΨ j) I N hI hN hNI
      (fun n hn => adBar_eq_one η Ψ j (by rw [← baseLift_map_residue, h0 n hn, map_one])) hi hf hU
end SlopeTestRemainingChoices
private theorem lc_desc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hq : Topology.IsQuotientMap π) {f : Y → Z} (h : IsLocallyConstant fun x => f (π x)) : IsLocallyConstant f :=
  fun s => hq.isOpen_preimage.1 (h s)
set_option maxHeartbeats 800000 in
private theorem aux (hI : CohInp) (hP : LemmaP) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ)
    [hl : Fact l.Prime] (hl2 : l ≠ 2) {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) l] (h2 : IsUnit (2 : O))
    (η : G ℚ Ω →* ℤˣ) (Ψ : G ℚ Ω →* Oˣ) (hη : IsLocallyConstant η) (hΨ : IsLocallyConstant (barChar O Ψ))
    (hΨc' : CharCont Ψ) (cc : G ℚ Ω) (hcc : ∃ φ : Ω →+* ℂ, ∀ x, φ (cc x) = starRingEnd ℂ (φ x)) (hηc : η cc = -1)
    (hΨc : Ψ cc = 1) (ι : GQ l →* G ℚ Ω) (hι : Continuous ι) (hinj : Function.Injective ι) (Kill : Set (G ℚ Ω))
    (hKi : ∀ g, g ∈ Kill ↔ ∃ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 ∧ g ∈ Ine (F := ℚ) A ∧
      g ∈ (rbar O η Ψ).ker) (hK : ∀ g ∈ Kill, r0 η Ψ g = 1)
    (hg : ∃ g, η g = 1 ∧ barChar O Ψ g = 1 ∧ cycMod ℚ Ω l 1 g = -1)
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (A : S → ValuationSubring Ω) (v₀ : S)
    (η' : GS Ω (S : Set (HeightOneSpectrum (𝓞 ℚ))) →* ℤˣ) (Ψ' : GS Ω (S : Set (HeightOneSpectrum (𝓞 ℚ))) →* Oˣ)
    (hS : ContainsAbove S l) (hA : ∀ v, IsPlaceOver (A v) v.1) (hr : ι.range = Dec (F := ℚ) (A v₀))
    (hv : ∀ v : S, ((l : ℕ) : 𝓞 ℚ) ∈ v.1.asIdeal ↔ v = v₀) (e1 : η'.comp (toGS Ω _) = η)
    (e2 : Ψ'.comp (toGS Ω _) = Ψ) :
    ∀ (U : Univ (GCond.noCondition O (η.comp ι) (Ψ.comp ι))) (I : Ideal U.R) (B : Univ (BoxCond Kill ι hι U I))
      (WB : WPres O ℤ (U.R ⧸ I)), IsLocPres U I WB → BoxPres B WB := by
  classical
  haveI : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  obtain ⟨hΦ, _, _, _⟩ := UpperTheory.galois_group_phi_condition hI.gf Ω l S hS
  have hq : Topology.IsQuotientMap (toGS Ω (S : Set (HeightOneSpectrum (𝓞 ℚ)))) := QuotientGroup.isQuotientMap_mk _
  have hπ := hq.continuous
  have e1' : ∀ g, η' (toGS Ω _ g) = η g := DFunLike.congr_fun e1
  have e2' : ∀ g, Ψ' (toGS Ω _ g) = Ψ g := DFunLike.congr_fun e2
  have e3 : ∀ g, barChar O Ψ' (toGS Ω _ g) = barChar O Ψ g := fun g =>
    congrArg (Units.map (residue O).toMonoidHom) (e2' g)
  have e4 : ∀ g, rbar O η' Ψ' (toGS Ω _ g) = rbar O η Ψ g := fun g =>
    SemidirectProduct.ext (congrArg (tor _) (e3 g)) (e1' g)
  have e5 : ∀ g, r0 η' Ψ' (toGS Ω _ g) = r0 η Ψ g := fun g =>
    SemidirectProduct.ext (congrArg (tor _) (e2' g)) (e1' g)
  have hη' : IsLocallyConstant η' := lc_desc hq (by simpa only [e1'] using hη)
  have hΨ' : IsLocallyConstant (barChar O Ψ') := lc_desc hq (by simpa only [e3] using hΨ)
  have hΨ'' : ∀ j : ℤ, AdicCont (maximalIdeal O) fun g => ((Ψ' g ^ j : Oˣ) : O) := fun j n =>
    lc_desc hq (by simpa only [e2'] using hΨc' j n)
  let H := (rbar O η Ψ).ker
  have hHc : IsClosed (H : Set (G ℚ Ω)) := H.isClosed_of_isOpen (rbar_open _ _ hη hΨ)
  let Nq : {v : S // v ≠ v₀} → Subgroup (G ℚ Ω) := fun q => Ine (F := ℚ) (A q.1) ⊓ H
  have hKill := UpperTheory.inertia_le_normal_iff_ker_le_and_inertia_le Ω l S A v₀ hS hA hv H fun g hg => by
    show rbar O η Ψ g = 1
    rw [← e4, show toGS Ω _ g = 1 from hg, map_one]
  have hN0 : ∀ q, ∀ n ∈ Nq q, r0 η' Ψ' (toGS Ω _ n) = 1 := fun q n hn => by
    rw [e5]
    refine hK n ((hKi n).2 ⟨A q.1, fun h => q.2 ((hv q.1).1 ?_), hn.1, hn.2⟩)
    have h' := hA q.1 ((l : ℕ) : 𝓞 ℚ)
    have e : algebraMap ℚ Ω (((l : ℕ) : 𝓞 ℚ) : ℚ) = (l : Ω) := by simp
    rw [e] at h'
    exact h'.1 h
  have hNn : ∀ q, ((Nq q).subgroupOf (Dec (F := ℚ) (A q.1))).Normal := fun q => by
    haveI := (UpperTheory.exists_decompositionField_frobenius_data Ω (A q.1) q.1.1 (hA q.1)).2.1
    exact inferInstanceAs ((Ine (F := ℚ) (A q.1)).subgroupOf (Dec (F := ℚ) (A q.1)) ⊓ H.subgroupOf _).Normal
  have hNc : ∀ q, IsClosed (Nq q : Set (G ℚ Ω)) := fun q =>
    (UpperTheory.exists_decompositionField_frobenius_data Ω (A q.1) q.1.1 (hA q.1)).2.2.1.inter hHc
  have hNi : ∀ q, ¬ l ∣ (Nq q).relIndex (Ine (F := ℚ) (A q.1)) := fun q =>
    UpperTheory.not_prime_dvd_relIndex_ker_inducedUnitaryRep l _ hl2 η (barChar O Ψ) _
  have key := boxPres_abs hP l hl2 (toGS Ω _) hq hΦ hη' hΨ'' (Kill := Kill) hι
    (fun q : {v : S // v ≠ v₀} => Dec (F := ℚ) (A q.1)) Nq (fun q => inf_le_left.trans (Ine_le_Dec _))
    (fun M _ hM => ((forall_congr' fun g => imp_congr_left (hKi g)).trans (hKill M hM)).trans (and_congr_right' Subtype.forall'))
    hN0
    (fun q => by
      obtain ⟨d1, d2, d3, d4, d5⟩ := UpperTheory.exists_decompositionField_frobenius_data Ω (A q.1) q.1.1 (hA q.1)
      haveI := hNn q
      have hφ : Continuous ((toGS Ω (S : Set (HeightOneSpectrum (𝓞 ℚ)))).comp (Dec (F := ℚ) (A q.1)).subtype) :=
        hπ.comp continuous_subtype_val
      refine locCond (η'.comp ((toGS Ω _).comp (Dec (F := ℚ) (A q.1)).subtype))
        (Ψ'.comp ((toGS Ω _).comp (Dec (F := ℚ) (A q.1)).subtype)) l h2 (hη'.comp_continuous hφ)
        (hΨ'.comp_continuous hφ) (fun j n => (hΨ'' j n).comp_continuous hφ) _ _ (d3.preimage continuous_subtype_val)
        ((hNc q).preimage continuous_subtype_val) (fun x hx => hx.1) (fun n hn => hN0 q n hn) ?_ d4
        fun n => d5 _ (pow_pos hl.out.pos n)
      rw [Subgroup.relIndex_subgroupOf (Ine_le_Dec _)]
      exact hNi q)
    (fun j => by
      obtain ⟨g, g1, g2, g3⟩ := hg
      have h := box_count hI Ω l _ _ hl2 S A v₀ hS hA hv ι hι hinj hr (adBar O η' Ψ' j)
        (adBar_open _ _ hη' hΨ' j) Nq (fun q => inf_le_left) hNn hNc
        (fun q n hn => adBar_eq_one _ _ j ((e4 n).trans hn.2)) hNi
        ⟨g, g3, adBar_eq_one _ _ j ((e4 g).trans (SemidirectProduct.ext (by
          show tor _ (barChar O Ψ g) = 1
          rw [g2, map_one]) g1))⟩ cc hcc
      have h2' : (2 : ResidueField O) ≠ 0 := map_ofNat (residue O) 2 ▸ (h2.map (residue O)).ne_zero
      have h3 := UpperTheory.finrank_ker_adRep_complexConj_sub_one_eq_boxDef O _ h2' η' (barChar O Ψ') (toGS Ω _ cc) ((e1' _).trans hηc)
        ((e3 _).trans (by
          show Units.map (residue O).toMonoidHom (Ψ cc) = 1
          rw [hΨc, map_one])) j
      exact ⟨h.1, h.2.trans (congrArg _ h3)⟩)
  subst e1 e2
  exact key
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
namespace UpperTheory.V.U3
theorem _root_.solution :
    CohInp → LemmaP → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) (U : D.ULoc) (B : Univ (BoxCond D.Kill D.ι D.ι_cont U (D.loc.It U))) (WB : WPres c.O ℤ (U.R ⧸ D.loc.It U)),
      IsLocPres U (D.loc.It U) WB → BoxPres B WB := by
  intro hI hP Ω _ _ _ K _ _ _ l hl c N hN e ψ D U B WB hW
  obtain ⟨hc, hf, hlm, -⟩ := UpperTheory.V.abelian₂.dvr_finite l c.O
  haveI := hc
  haveI : Finite (ResidueField c.O) := hf
  haveI : CharP (ResidueField c.O) l := (CharP.charP_iff_prime_eq_zero hl.out).2 (by
    rw [← map_natCast (residue c.O), residue_eq_zero_iff]; exact hlm)
  haveI : IsNoetherianRing c.O := @PrincipalIdealRing.isNoetherianRing c.O _ c.dvr.toIsPrincipalIdealRing
  obtain ⟨-, hηc, hΨc, hη, hΨ, hK, h2, -⟩ := dat_facts D
  obtain ⟨-, -, -, -, hinj, -⟩ := dat_loc D
  obtain ⟨S, A, v₀, η', Ψ', hS, hA, hr, hv, e1, e2⟩ := UpperTheory.exists_finite_place_set_factoring_through_GS D
  exact aux hI hP l D.gd.l_odd h2 D.η D.Ψ hη hΨ D.Ψ_cont D.cc D.conj hηc hΨc D.ι D.ι_cont hinj D.Kill
    (fun _ => Iff.rfl) hK (UpperTheory.exists_galois_cyclotomic_neg_one_trivial_on_eta_psi D) S A v₀ η' Ψ' hS hA hr hv e1 e2 U _ B WB hW
end UpperTheory.V.U3
