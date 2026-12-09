-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.RowTie.exists_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:03:49.841186+00:00
-- url     : https://prove2.me/submissions/5d275a5d-654e-4a75-9926-72617d2759ee

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Theorems.hex_f3.hex_99.Thm_GlobalTheory_Mem_Col2_RowTie_ufGL_ratHom
import Theorems.hex_f2.hex_e9.Thm_GlobalTheory_Mem_Col2_RowTie_ufGL_mem
import Theorems.hex_ac.hex_e2.Thm_GlobalTheory_Mem_Col2_RowTie_decoOf_eq
import Theorems.hex_83.hex_18.Thm_GlobalTheory_Mem_Col2_RowTie_L_empty
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_ab.hex_7f.Thm_Formalism_L2_Col_adToCls_injective
import Theorems.hex_62.hex_d3.Thm_Formalism_L2_Col_adToCls_mk
import Theorems.hex_39.hex_95.Thm_Formalism_L2_Col_rlc_ratHom_apply
import Theorems.hex_db.hex_28.Thm_Formalism_L2_Col_rlc_ratHom_stabRat
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_Col_rlc_rel_of_orbit
import Theorems.hex_b2.hex_0a.Thm_Formalism_L2_Col_stabRat_injective
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_d0.hex_b6.Thm_GlobalTheory_FramedForms_deco_smul
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c3.hex_3f.Thm_GlobalTheory_LvT_ValEq_exists_lift
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_59.hex_82.Thm_GlobalTheory_Mem_Col2_PtExist_exists_isPtOf_cm
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_19.hex_ab.Thm_GlobalTheory_Mem_DetClass_exists_lift
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_TestLat_WeylLocal_exists_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.BranchFormula.expOf_apply
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastCol
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastRow
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_up
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.RowTie
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.UG
open scoped TensorProduct
variable {X : Fields} (hc : CMData X.F X.E) {n : ℕ} [NeZero n] {SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) (pref : DecoF X.E n ∅ SG Q → Prop) (σ : X.K →+* ℂ)
local notation "ιA" => inclE (F := X.F) (FiniteAdeleRing (𝓞 X.F) X.F)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Col2.RowTie
theorem _root_.solution (hQ : Q = ∅) (hs : ∀ P ∈ uSG SG ∅, conjPrime₂ P ∉ uSG SG ∅) (f : ℕ) (J : Matrix (Fin n) (Fin n) X.E) (hJ : J = 1)
    (bad : Set (HeightOneSpectrum (𝓞 X.F))) (hb : bad = plUnder X.F SG) :
    ∃ (L : StepLevel X.F X.E hc.sig J 1 f bad)
      (R : RecCls hc J L.Lb L.U (stp Λ Θ pref).Stab fun c => ((stp Λ Θ pref).rep c).1.1.deco.1.N),
      (∀ x, x ∈ L.Lb ↔ x ∈ stdLat X.E n) ∧ (∀ c, IsPtOf hc (R.y c).1 ((stp Λ Θ pref).rep c).1.1) ∧
      (∀ c (x : GL (Fin n) (AfE X.F X.E)) (q : DecoF X.E n ∅ SG Q), IsPtOf hc ((R.y c).1 * x) q →
        (x ∈ L.U ↔ ∃ κ : (stp Λ Θ pref).G c.1, (stp Λ Θ pref).gam c.1 κ = 1 ∧
          ((stp Λ Θ pref).act c.1 κ ((stp Λ Θ pref).rep c)).1.1 = q)) ∧
      (∀ c (x : L.U) (κ : (stp Λ Θ pref).G c.1), (stp Λ Θ pref).gam c.1 κ = 1 →
        IsPtOf hc ((R.y c).1 * x.1) ((stp Λ Θ pref).act c.1 κ ((stp Λ Θ pref).rep c)).1.1 →
        ((L.chi x : ℂˣ) : ℂ) = σ (((stp Λ Θ pref).chr c.1 κ : X.Kˣ) : X.K)) ∧
      (∀ c s, (R.stabI c s).1 = (stp Λ Θ pref).gam c.1 s.1) ∧
      ∀ c (s : (stp Λ Θ pref).Stab c) (κ : L.U), (R.y c).1 = bc ιA (R.stabI c s).1 * (R.y c).1 * κ.1 →
        ((L.chi κ : ℂˣ) : ℂ) = σ (((stp Λ Θ pref).chr c.1 s.1 : X.Kˣ) : X.K) := by
  classical
  subst hQ hJ hb
  have hΘ : ∀ _ : Unit, Θ = LevQFam.top X.E X.K n ∅ := fun _ => funext fun P => absurd P.2 (Finset.notMem_empty _)
  have hLb : baseLb X.E n ∅ = stdLat X.E n := L_empty _
  choose y hy using fun c : (stp Λ Θ pref).Cl => PtExist.exists_isPtOf_cm hc n ∅ SG ∅ ((stp Λ Θ pref).rep c).1.1
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _) (by simpa using hs)
  let Y : (stp Λ Θ pref).Cl → UAd hc n := fun c => ⟨y c, (hy c).uni⟩
  have hd : ∀ c, decoOf ∅ SG (Y c).1 = ((stp Λ Θ pref).rep c).1.1.deco := fun c => decoOf_eq hc (hy c)
  have lift : ∀ c (q : (stp Λ Θ pref).D c.1) (g₀ : UF X.E n × Λ.grp), g₀ • ((stp Λ Θ pref).rep c).1.1.deco = q.1.1.deco →
      ∃ g : (stp Λ Θ pref).G c.1, (g.1, g.2.1) = g₀ ∧ (stp Λ Θ pref).act c.1 g ((stp Λ Θ pref).rep c) = q :=
    fun c q g₀ h => StepZero.exists_lift pref (fun _ => rfl) (fun _ => rfl) hΘ c.1 _ q g₀ h
  have orb : ∀ c (x : GL (Fin n) (AfE X.F X.E)) (hx : x ∈ UAd hc n) (κ : (stp Λ Θ pref).G c.1),
      decoOf ∅ SG x = ((stp Λ Θ pref).act c.1 κ ((stp Λ Θ pref).rep c)).1.1.deco →
      ∃ k : levU hc n ∅ SG Λ.grp, Formalism.L2.Col.levRed hc n ∅ SG Λ.grp k = κ.2.1 ∧ x = bc ιA (ufGL X.E n κ.1) * y c * k.1⁻¹ := by
    intro c x hx κ h
    obtain ⟨γ, k, h1, h2, h3⟩ := rlc_rel_of_orbit hc n ∅ SG Λ.grp (x := ⟨x, hx⟩) (y := Y c) (κ.1, κ.2.1)
      (by rw [h, hd]; exact StepZero.deco_smul pref (fun _ => rfl) c.1 κ _)
    refine ⟨k, h2, ?_⟩
    have e : ufGL X.E n κ.1 = γ.1 := by rw [← show ratHom hc n γ = κ.1 from h1, ufGL_ratHom]
    rw [e]
    exact h3
  have hchi : ∀ (x : (lev hc Λ σ f).U) (k : levU hc n ∅ SG Λ.grp) b (κ : (stp Λ Θ pref).G b), Formalism.L2.Col.levRed hc n ∅ SG Λ.grp k = κ.2.1 → x.1 = k.1⁻¹ →
      (((lev hc Λ σ f).chi x : ℂˣ) : ℂ) = σ (((stp Λ Θ pref).chr b κ : X.Kˣ) : X.K) := by
    intro x k b κ h1 h2
    obtain rfl : x = (k⁻¹ : levU hc n ∅ SG Λ.grp) := Subtype.ext h2
    show (((Units.map σ.toMonoidHom (Λ.chr (Formalism.L2.Col.levRed hc n ∅ SG Λ.grp k⁻¹)))⁻¹ : ℂˣ) : ℂ) =
      σ ((Λ.chr κ.2.1 * Θ.chr κ.2.2 : X.Kˣ) : X.K)
    rw [StepZero.chr_eq_one (hΘ ()), mul_one, map_inv, map_inv, map_inv, inv_inv, h1]
    rfl
  let st : ∀ c, (stp Λ Θ pref).Stab c →* UJ (hc.sig : X.E →+* X.E) (1 : Matrix (Fin n) (Fin n) X.E) := fun c =>
    (((stp Λ Θ pref).gam c.1).comp (Subgroup.subtype _)).codRestrict _ fun s => ufGL_mem hc s.1.1
  have sm := rlc_decoOf_sm hc n ∅ SG Λ.grp
  have hinj : Function.Injective (ufGL X.E n) := fun a b h => Subtype.ext ((toGLm X.E n).injective h)
  refine ⟨lev hc Λ σ f, ⟨Y, ?_, fun c x => ?_, st, fun c => ?_, fun c γ hγ => ?_, fun c s x => ?_⟩,
    fun x => by rw [← hLb]; rfl, hy, fun c x q hq => ?_, fun c x κ h1 h2 => ?_, fun _ _ => rfl, fun c s κ h => ?_⟩
  · have h1 := StepZero.clMap_bijective (ST := ∅) (y := Ys.triv X n) (Λ := fun _ : Unit => Λ) (Θ := fun _ => Θ) pref
      (fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩) (fun _ => rfl) (fun _ => rfl) hΘ
    have h2 : Function.Bijective (adToCls hc n ∅ SG Λ.grp ∘ fun c => (Quotient.mk'' (Y c) : AdCl hc n ∅ SG Λ.grp)) := by
      convert h1 using 1
      funext c
      show adToCls hc n ∅ SG Λ.grp (Quotient.mk'' (Y c)) = _
      rw [adToCls_mk, hd]
      rfl
    exact ⟨h2.1.of_comp, fun a => by
      obtain ⟨c, e⟩ := h2.2 (adToCls hc n ∅ SG Λ.grp a)
      exact ⟨c, adToCls_injective hc n ∅ SG Λ.grp e⟩⟩
  · have := (hy c).lat x
    rw [← hLb] at this
    exact this
  · rw [injective_iff_map_eq_one]
    intro s h
    have h1 : s.1.1 = 1 := hinj ((congrArg Subtype.val h).trans (map_one _).symm)
    have h2 : stabRat hc n ∅ SG Λ.grp ((stp Λ Θ pref).rep c).1.1.deco
        ⟨(s.1.1, s.1.2.1), (StepZero.deco_smul pref (fun _ => rfl) c.1 s.1 _).symm.trans (congrArg (fun q => q.1.1.deco) s.2)⟩ = 1 := by
      apply (ratHom_bijective hc n).1
      rw [rlc_ratHom_stabRat, map_one]
      exact h1
    have h3 := (injective_iff_map_eq_one _).1 (stabRat_injective hc n ∅ SG Λ.grp _) _ h2
    refine Subtype.ext (Prod.ext h1 (Prod.ext (congrArg (fun a => a.1.2) h3) (Subtype.ext (funext fun P => ?_))))
    exact absurd P.2 (Finset.notMem_empty _)
  · constructor
    · rintro ⟨s, e⟩
      obtain ⟨k, -, h2⟩ := orb c (y c) (hy c).uni s.1 ((hd c).trans (congrArg (fun q => q.1.1.deco) s.2).symm)
      refine ⟨k.1, k.2, ?_⟩
      have e' : ufGL X.E n s.1.1 = γ := congrArg Subtype.val e
      rw [e'] at h2
      show y c * k.1 * (y c)⁻¹ = _
      have h3 : y c = bc ιA γ * y c * k.1⁻¹ := h2
      rw [mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq]
      exact h3
    · rintro ⟨k, hk, e⟩
      have e' : y c * k * (y c)⁻¹ = bc ιA γ := e
      have h1 := sm ⟨γ, hγ⟩ ⟨k, hk⟩ (Y c)
      have h2 : bc (iA X.F X.E) γ * (Y c).1 * k⁻¹ = (Y c).1 := by
        show bc ιA γ * y c * k⁻¹ = y c
        rw [← e']
        group
      rw [show bc (iA X.F X.E) ((⟨γ, hγ⟩ : URat hc n) : GL (Fin n) X.E) * (Y c).1 *
        (((⟨k, hk⟩ : levU hc n ∅ SG Λ.grp) : GL (Fin n) (AfE X.F X.E)))⁻¹ = (Y c).1 from h2, hd] at h1
      obtain ⟨g, h3, h4⟩ := lift c _ _ h1.symm
      refine ⟨⟨g, h4⟩, Subtype.ext ?_⟩
      show ufGL X.E n g.1 = γ
      rw [show g.1 = ratHom hc n ⟨γ, hγ⟩ from congrArg Prod.fst h3, ufGL_ratHom]
  · have h1 : gmap s.1.1.1 ((stp Λ Θ pref).rep c).1.1.deco.1.N = ((stp Λ Θ pref).rep c).1.1.deco.1.N :=
      congrArg (fun q => q.1.1.deco.1.N) s.2
    obtain ⟨γ, hγ⟩ := (ratHom_bijective hc n).2 s.1.1
    have h2 : ((st c s : GL (Fin n) X.E) : Matrix (Fin n) (Fin n) X.E) *ᵥ x = s.1.1.1 x := by
      show ((ufGL X.E n s.1.1 : GL (Fin n) X.E) : Matrix (Fin n) (Fin n) X.E) *ᵥ x = _
      rw [← hγ, ufGL_ratHom, rlc_ratHom_apply]
    rw [h2]
    conv_rhs => rw [← h1]
    exact (Submodule.mem_map_equiv _ (e := s.1.1.1.restrictScalars (𝓞 X.E))).trans (by simp) |>.symm
  · constructor
    · intro hx
      have h1 := sm 1 ⟨x⁻¹, inv_mem hx⟩ (Y c)
      rw [show bc (iA X.F X.E) ((1 : URat hc n) : GL (Fin n) X.E) * (Y c).1 *
        (((⟨x⁻¹, inv_mem hx⟩ : levU hc n ∅ SG Λ.grp) : GL (Fin n) (AfE X.F X.E)))⁻¹ = (Y c).1 * x by simp, hd,
        decoOf_eq hc hq] at h1
      obtain ⟨g, h3, h4⟩ := lift c (trivPt X n ∅ SG ∅ q) _ h1.symm
      refine ⟨g, ?_, congrArg (fun q => q.1.1) h4⟩
      show ufGL X.E n g.1 = 1
      rw [show g.1 = ratHom hc n 1 from congrArg Prod.fst h3, map_one, map_one]
    · rintro ⟨κ, h1, rfl⟩
      obtain ⟨k, -, h2⟩ := orb c (y c * x) hq.uni κ (decoOf_eq hc hq)
      have h5 : ufGL X.E n κ.1 = 1 := h1
      have h6 : y c * x = y c * k.1⁻¹ := h2.trans (by rw [h5, map_one, one_mul])
      rw [show x = k.1⁻¹ from mul_left_cancel h6]
      exact inv_mem k.2
  · obtain ⟨k, h3, h4⟩ := orb c (y c * x.1) h2.uni κ (decoOf_eq hc h2)
    have h5 : ufGL X.E n κ.1 = 1 := h1
    have h6 : y c * x.1 = y c * k.1⁻¹ := h4.trans (by rw [h5, map_one, one_mul])
    exact hchi x k _ κ h3 (mul_left_cancel h6)
  · obtain ⟨k, h3, h4⟩ := orb c (y c) (hy c).uni s.1 ((hd c).trans (congrArg (fun q => q.1.1.deco) s.2).symm)
    exact hchi κ k _ s.1 h3 (mul_left_cancel (h.symm.trans h4))
end GlobalTheory.Mem.Col2.RowTie
