-- Prove2me | solution 1 for GlobalTheory.DistRel.thURel_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:07:28.876513+00:00
-- url     : https://prove2.me/submissions/4636dbe5-640d-4677-87c2-a61e87896397

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumHeckeIndicatorIntegralEqPrimitiveStatement
import Definitions.hex_d7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceChartFiniteAdeleTensorLevelsStatement
import Definitions.hex_b1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitiveStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement
import Definitions.hex_89.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplitStatement
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_8a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlacesStatement
import Definitions.hex_33.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvNatPowRpowNegHalfEvenEqPow
import Definitions.hex_87.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDetRootOfDetAt
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenPlacesAdmissibleGoodSetup
import Definitions.hex_2b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqSelfOfGoodCharsStatement
import Definitions.hex_c2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalCharSpreadCommutesWithRestrictionStatement
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_5b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniversalTwistedSeriesDistributionOfCompatibilit
import Theorems.hex_f8.hex_4b.Thm_GlobalTheory_DistRel_specU_grpSum
import Theorems.hex_22.hex_73.Thm_GlobalTheory_DistRel_PqF_tmul
import Theorems.hex_15.hex_02.Thm_GlobalTheory_DistRel_coord_eq_delOf
import Theorems.hex_52.hex_2b.Thm_GlobalTheory_DistRel_coord_congr
import Theorems.hex_5b.hex_9a.Thm_GlobalTheory_DistRel_isOpen_coord
import Theorems.hex_24.hex_bf.Thm_GlobalTheory_DistRel_isDC_of_rep
import Theorems.hex_81.hex_4f.Thm_GlobalTheory_DistRel_absNorm_eq_normV
import Theorems.hex_86.hex_c7.Thm_GlobalTheory_DistRel_closed_erase
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_9a.hex_08.Thm_GlobalTheory_AbLaw_SecOn_coord_congr
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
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
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_78.hex_e2.Thm_GlobalTheory_ChoiceAdm_adm_half_of_good_of_split_disjoint
import Theorems.hex_20.hex_77.Thm_GlobalTheory_ChoiceAdm_exists_idem
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_1a.hex_e5.Thm_GlobalTheory_DistRel_mu_unram
import Theorems.hex_83.hex_3f.Thm_GlobalTheory_DistRel_xi_rel
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9d.hex_7e.Thm_GlobalTheory_ExportSeries_idemAt_eq
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_FlagData_exists_data
import Theorems.hex_5f.hex_a9.Thm_GlobalTheory_GalChar_delOf_laws
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_GalChar_isConjPl_symm
import Theorems.hex_a6.hex_d3.Thm_GlobalTheory_GalChar_isConjPl_unique
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a8.hex_68.Thm_GlobalTheory_Hk3_SplitMatch_exists_data
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_48.hex_d5.Thm_GlobalTheory_ParahoricLift_isConjPl_symm
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_c5.hex_dc.Thm_GlobalTheory_PstFaithful_exists_idem
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_62.hex_a2.Thm_GlobalTheory_SeriesTie_CellTie_injective_rdK
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SeriesTie_CellTie_thU_empty
import Theorems.hex_e7.hex_c3.Thm_GlobalTheory_SeriesTie_CellTie_thU_of_rat
import Theorems.hex_b2.hex_87.Thm_GlobalTheory_SeriesTie_ExportTie_thU_empty
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_9a.hex_39.Thm_GlobalTheory_SeriesTie_Faithful_injective_rdK
import Theorems.hex_f9.hex_05.Thm_GlobalTheory_SeriesTie_Setup_Good_weil_base
import Theorems.hex_6e.hex_2e.Thm_GlobalTheory_SeriesTie_delU_eq_spread
import Theorems.hex_e6.hex_a0.Thm_GlobalTheory_SeriesTie_rdK_tmul
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_SplitLinear_Law_congr
import Theorems.hex_37.hex_5c.Thm_GlobalTheory_T_admissibleConjugatePairPlaces_eq_self_of_good_chars
import Theorems.hex_f8.hex_c3.Thm_GlobalTheory_T_artinMap_splitPlaceUniformiser_eq_frobenius_inv
import Theorems.hex_56.hex_9d.Thm_GlobalTheory_T_modulus_unramifiedChar_det_heckeDoubleCoset_split
import Theorems.hex_2b.hex_e0.Thm_GlobalTheory_T_universalChar_spread_commutes_with_restriction
import Theorems.hex_07.hex_5f.Thm_GlobalTheory_TwistDet_isConjPl_symm
import Theorems.hex_56.hex_38.Thm_GlobalTheory_TwistDet_isConjPl_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_UnitarySwap_SelfDual_pair
import Theorems.hex_2c.hex_85.Thm_GlobalTheory_UnivGood_univOf_good
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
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
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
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
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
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
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.DistRel
open Classical
open Formalism.IndefR.Links (PolF)
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
set_option maxHeartbeats 4000000
namespace GlobalTheory.DistRel
theorem _root_.solution {ρ : Setup X} (hρ : ρ.Good) {Y : NExp D.R D.host D.what₂ D.LL0 N X} (rd : Rds Y ρ) (T : Comparison₂ hρ rd)
    (hU : GlobalTheory.UnivChar.IsUnivChar Y) (hH : ∀ i j b, HeckeRead (rd i j b))
    (hR : ∀ i, X.NonzeroIndexPlace i → ∀ j b, RatUniv (rd i j b)) :
    GlobalTheory.TwSys.ThURel Y := by
  intro i hi j hj b
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
  have hj' : j' < D.R.m := by have := (Finset.mem_Icc.1 hj).2; omega
  set J : Fin D.R.m := ⟨j', hj'⟩ with hJ
  refine ⟨ρ.ch i, true, (hρ.ch i).pair, fun M k χ a => ?_, ?_⟩
  · rw [(T i J b).thU_empty M a]
    simp [Formalism.MainNotions.IntegralHeckeForms.specU]
    rfl
  intro M d Q a _ hQ hcls hlev hgood P Pb hP hPb hne hconj hch k χ χ' hχ σ hσ

  have hQ'Q : ((Q.erase P).erase Pb) ⊆ Q := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hsplit : ∀ v ∈ Q, IsSplitPl D.host v := hQ.1
  have hS0 : Disjoint Q (X.S0 i) := hQ.2.1
  have hclQ : ∀ v ∈ Q, ∀ w, Formalism.BasicNotions.IsConjPl D.host v w → w ∈ Q := hQ.2.2
  have hclQ' := closed_erase hclQ hconj
  have hlQ : ∀ v ∈ Q, v ∉ placesOver D.host.E (X.l i) := fun v hv hl =>
    Finset.disjoint_left.1 hS0 hv (X.twistExcludedPlaces_contains_residueChar i hl)
  have hA : admissibleConjugatePairPlaces X i Q M = Q := GlobalTheory.T.admissibleConjugatePairPlaces_eq_self_of_good_chars D N X i M Q d hsplit hclQ hgood (Or.inr hlQ)
  have hA' : admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M = ((Q.erase P).erase Pb) := GlobalTheory.T.admissibleConjugatePairPlaces_eq_self_of_good_chars D N X i M ((Q.erase P).erase Pb) d (fun v hv => hsplit v (hQ'Q hv)) hclQ'
    (fun v hv => hgood v (hQ'Q hv)) (Or.inr fun v hv => hlQ v (hQ'Q hv))
  have hPQ' : P ∉ ((Q.erase P).erase Pb) := fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h) rfl
  have hPbQ' : Pb ∉ ((Q.erase P).erase Pb) := fun h => Finset.ne_of_mem_erase h rfl
  have hPbch : Pb ∉ ρ.ch i := ((hρ.ch i).pair P Pb hconj hne).1 hch
  set H := half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M) with hHdef
  set H' := half (ρ.ch i) (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) with hH'def
  have hsubH : ∀ w ∈ H', w ∈ H := fun w hw => by
    rw [hH'def, mem_half, hA'] at hw
    rw [hHdef, mem_half, hA]
    exact ⟨hQ'Q hw.1, hw.2⟩
  have hPH : P ∈ H := by rw [hHdef, mem_half, hA]; exact ⟨hP, hch⟩
  have hHH : ∀ v ∈ H, v ∈ H' ↔ v ≠ P := fun v hv => by
    rw [hHdef, mem_half, hA] at hv
    rw [hH'def, mem_half, hA']
    constructor
    · rintro ⟨h1, -⟩ rfl
      exact hPQ' h1
    · intro h
      refine ⟨Finset.mem_erase.2 ⟨fun e => hPbch (e ▸ hv.2), Finset.mem_erase.2 ⟨h, hv.1⟩⟩, hv.2⟩

  have hclA : ∀ v ∈ admissibleConjugatePairPlaces X i Q M, ∀ w, Formalism.BasicNotions.IsConjPl D.host v w → w ∈ admissibleConjugatePairPlaces X i Q M := by rw [hA]; exact hclQ
  have hclA' : ∀ v ∈ admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M, ∀ w, Formalism.BasicNotions.IsConjPl D.host v w → w ∈ admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M := by
    rw [hA']; exact hclQ'
  have hcoord : ∀ v ∈ H', coord Y i (admissibleConjugatePairPlaces X i Q M) M v = coord Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M v := fun v hv =>
    coord_congr hU i M hclA hclA' (mem_half.1 (hsubH v hv)).1 (mem_half.1 hv).1
  have hdel : ∀ v ∈ H', (univOf Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M ρ.rc).del v = (univOf Y i (admissibleConjugatePairPlaces X i Q M) M ρ.rc).del v :=
    fun v hv => by simp only [univOf]; rw [hcoord v hv]
  have hkap : ∀ v ∈ H', (univOf Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M ρ.rc).kap v = (univOf Y i (admissibleConjugatePairPlaces X i Q M) M ρ.rc).kap v :=
    fun v hv => by simp only [univOf]; rw [hcoord v hv]

  have hsplitP := hsplit P hP
  obtain ⟨e0, he0⟩ := GlobalTheory.ChoiceAdm.exists_idem hsplitP
  have he : IsIdemAt (idemAt P) P := by rw [idemAt_eq he0]; exact he0
  obtain ⟨ϖ, hϖ1, hϖ2⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self P.asIdeal P.ne_bot P.isPrime.ne_top 2 le_rfl)
  have hϖ0 : (ϖ : D.host.E) ≠ 0 := fun h0 => hϖ2 (by rw [show ϖ = 0 from Subtype.ext h0]; exact zero_mem _)
  have hee : idemAt P * idemAt P = idemAt P := he.1.1
  let x : (AE D)ˣ := Units.mkOfMulEqOne (idemAt P * incA D (ϖ : D.host.E) + (1 - idemAt P))
    (idemAt P * incA D (ϖ : D.host.E)⁻¹ + (1 - idemAt P)) (by
      have h1 : incA D (ϖ : D.host.E) * incA D (ϖ : D.host.E)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hϖ0, map_one]
      linear_combination (incA D (ϖ : D.host.E) * incA D (ϖ : D.host.E)⁻¹ - incA D (ϖ : D.host.E) -
        incA D (ϖ : D.host.E)⁻¹ + 1) * hee + idemAt P * h1)
  have hx : (x : AE D) = idemAt P * incA D (ϖ : D.host.E) + (1 - idemAt P) := rfl
  obtain ⟨α, R, -, hαR, -⟩ := GlobalTheory.Hk3.SplitMatch.exists_data he hϖ1 hϖ2 (Links.Wc D J)
  have hα : ∀ k ∈ Finset.Icc 1 (Links.Wc D J).rank, IsHeckeElt (Links.Wc D J) (idemAt P) (ϖ : D.host.E) k (α k) ∧
      (∀ γ ∈ R k, SuppAt (idemAt P) (Links.Wc D J) γ) ∧
      Mult.IsCosetRep (Links.Wc D J) (Mult.locPart (Links.Wc D J) (KsphC (Links.Wc D J) ∅) (idemAt P)) (α k) (R k) :=
    fun k hk => hαR k (Finset.mem_Icc.1 hk).2

  have hadm := GlobalTheory.ChoiceAdm.adm_half_of_good_of_split_disjoint D N X ρ hρ i J b (admissibleConjugatePairPlaces X i Q M) (by rw [hA]; exact hsplit) (by rw [hA]; exact hS0)
  have hXi := xi_rel (ρ.B i J b) (hρ.base i J b) (hρ.latT i J b) (hρ.weil_base i J b)
    (univOf Y i (admissibleConjugatePairPlaces X i Q M) M ρ.rc) (univOf Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M ρ.rc) (ρ.β J) hadm
    (GlobalTheory.UnivGood.univOf_good D N X ρ hρ Y i Q M) (GlobalTheory.UnivGood.univOf_good D N X ρ hρ Y i ((Q.erase P).erase Pb) M) hPH
    (fun w hw => hsubH w hw) hHH hdel hkap hϖ1 hϖ2 x hx α R hα

  have hIR : InRange X i Q := ⟨hsplit, hcls, hS0⟩
  have hIR' : InRange X i ((Q.erase P).erase Pb) := ⟨fun v hv => hsplit v (hQ'Q hv), fun v hv => hcls v (hQ'Q hv),
    Finset.disjoint_of_subset_left hQ'Q hS0⟩
  obtain ⟨x1, hx1, hT1⟩ := (T i J b).thU_of_rat (hR i hi J b) M hIR hlev
  obtain ⟨x2, hx2, hT2⟩ := (T i J b).thU_of_rat (hR i hi J b) M hIR' (Finset.disjoint_of_subset_left hQ'Q hlev)
  change Formalism.MainNotions.IntegralHeckeForms.specU Y i ((J : ℕ) + 1) b Q M k χ (Y.thU i ((J : ℕ) + 1) b Q M a) = GlobalTheory.TwSys.PqF Y i ((J : ℕ) + 1) b k P _
    (Formalism.MainNotions.IntegralHeckeForms.specU Y i ((J : ℕ) + 1) b ((Q.erase P).erase Pb) M k χ' (Y.thU i ((J : ℕ) + 1) b ((Q.erase P).erase Pb) M a))
  rw [hT1, hT2, specU_grpSum, specU_grpSum, map_sum]
  apply (T i J b).injective_rdK k
  funext g

  set E : (↥H → ZMod (X.l i ^ M)) → ℂ := fun c =>
    ρ.eOk i b k ((χ (Multiplicative.ofAdd (spread Y i Q M (ρ.ch i) c)) : (X.Ok i k)ˣ) : X.Ok i k) with hE
  set E' : (↥H' → ZMod (X.l i ^ M)) → ℂ := fun c =>
    ρ.eOk i b k ((χ' (Multiplicative.ofAdd (spread Y i ((Q.erase P).erase Pb) M (ρ.ch i) c)) : (X.Ok i k)ˣ) : X.Ok i k) with hE'
  set Ξ := ρ.xi i J b Y Q M ((T i J b).cls a) ((T i J b).coef a) with hΞ
  set Ξ' := ρ.xi i J b Y ((Q.erase P).erase Pb) M ((T i J b).cls a) ((T i J b).coef a) with hΞ'
  set yv : ℂ := ρ.eOk i b k ((χ' (Y.delU i ((Q.erase P).erase Pb) M σ) : (X.Ok i k)ˣ) : X.Ok i k) with hyv
  set q : ℂ := ((normV P : ℕ) : ℂ) with hq

  have hHk : ∀ n ∈ Finset.Icc 1 D.R.r, ∀ (f : Y.Fm i ((J : ℕ) + 1) b),
      rd i J b (Y.hkF i ((J : ℕ) + 1) b n P f) g = ((((ρ.B i J b).mu x : Circle) : ℂ) ^ n)⁻¹ *
        (q ^ (n * ((Links.Vc D J).rank / 2)))⁻¹ * ∑ γ ∈ R n, rd i J b f (g * γ) := by
    intro n hn f
    have hn' : n ∈ Finset.Icc 1 (Links.Wc D J).rank := by rw [FWT.rank_Wc]; exact hn
    have hk : Formalism.MainNotions.IntegralHeckeForms.HkIdx i n P :=
      ⟨(Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2, hsplitP, fun h => Finset.disjoint_left.1 hS0 hP h⟩
    obtain ⟨hdc, h1⟩ := isDC_of_rep hρ J b hk he (hα n hn').1.2.1 (hα n hn').2.1 (hα n hn').2.2
    have hmu := (GlobalTheory.T.modulus_unramifiedChar_det_heckeDoubleCoset_split D (Links.Wc D J) P (idemAt P) he ϖ hϖ1 hϖ2 x hx n (α n) (hα n hn').1 1 h1 1 h1
      (GlobalTheory.VecInv.detAt (idemAt P) hee (Links.Wc D J) (α n)) (by
        rw [one_mul, mul_one]; exact GlobalTheory.VecInv.isDetAt_detAt _ hee _ _)).2 Circle ((ρ.B i J b).mu)
      (fun y h1 h2 h3 => mu_unram (ρ.B i J b) (hρ.base i J b) hadm hPH y h1 h2 h3)
    rw [hH i J b n P hk (α n) (R n) _ ⟨idemAt P, ϖ, he, hϖ1, hϖ2, (hα n hn').1⟩ hdc
      (GlobalTheory.VecInv.isDetAt_detAt _ hee _ _) f g, hmu]
    push_cast
    rfl

  set δ : ↥H' → ZMod (X.l i ^ M) :=
    Multiplicative.toAdd ((univOf Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M ρ.rc).delQ H' x) with hδ
  have hδw : ∀ w : ↥H', δ w = -Multiplicative.toAdd (coord Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M w.1 σ) := by
    intro w
    have hwA : w.1 ∈ admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M := (mem_half.1 w.2).1
    have hwQ' : w.1 ∈ (Q.erase P).erase Pb := by rw [← hA']; exact hwA
    have hPw : P ∉ GlobalTheory.GalChar.pair D.host w.1 := by
      rintro (h | h)
      · exact hPQ' (h ▸ hwQ')
      · exact hPbQ' (GlobalTheory.GalChar.isConjPl_unique hconj (GlobalTheory.GalChar.isConjPl_symm h) ▸ hwQ')
    have hunr : ∀ τ ∈ Ine (F := D.host.E) (N.plOm.1 P), coord Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M w.1 τ = 1 := by
      intro τ hτ
      refine Multiplicative.toAdd.injective ?_
      rw [coord_eq_delOf hU i M hclA' hwA τ,
        (GlobalTheory.GalChar.delOf_laws D.host X.cc (X.l i) M _).2.2.2 P hPw (N.plOm.1 P) (N.plOm.2 P) τ hτ]
    have hart := GlobalTheory.T.artinMap_splitPlaceUniformiser_eq_frobenius_inv D N.Om (Multiplicative (ZMod (X.l i ^ M))) ρ.rc hρ.rc
      (coord Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M w.1) (isOpen_coord _ _ _ _ _) P (idemAt P) he ϖ hϖ1 hϖ2 x hx
      (N.plOm.1 P) (N.plOm.2 P) hunr σ hσ
    simp only [hδ, UnivTwist.delQ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    change Multiplicative.toAdd (ρ.rc.pull (coord Y i (admissibleConjugatePairPlaces X i ((Q.erase P).erase Pb) M) M w.1) x) = _
    rw [hart, toAdd_inv]
  have hTW : Formalism.MainNotions.NAdm.TWSet X i ((Q.erase P).erase Pb) := fun v hv => ⟨hsplit v (hQ'Q hv), hlQ v (hQ'Q hv)⟩
  have hspδ : spread Y i ((Q.erase P).erase Pb) M (ρ.ch i) δ =
      -Multiplicative.toAdd (Y.delU i ((Q.erase P).erase Pb) M σ) := by
    rw [delU_eq_spread hU hTW (hρ.ch i) σ, ← map_neg]
    congr 1
    funext w
    rw [hδw w]
    rfl
  have hE'shift : ∀ (n : ℕ) (c : ↥H' → ZMod (X.l i ^ M)), E' (c - n • δ) = E' c * yv ^ n := by
    intro n c
    simp only [hE', hyv, map_sub, map_nsmul, hspδ, smul_neg, sub_neg_eq_add, ofAdd_add, ofAdd_nsmul, ofAdd_toAdd, map_mul,
      map_pow, Units.val_mul, Units.val_pow_eq_pow_val]

  have eL : (rdK (rd i J b) hρ k (∑ c, ((χ (Multiplicative.ofAdd (spread Y i Q M (ρ.ch i) c)) : (X.Ok i k)ˣ) : X.Ok i k) ⊗ₜ[X.O i]
      x1 c)) g = ∑ c, E c * Ξ c g := by
    simp only [map_sum, rdK_tmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx1]
    rfl
  have eR : (rdK (rd i J b) hρ k (∑ c, GlobalTheory.TwSys.PqF Y i ((J : ℕ) + 1) b k P
      ((Formalism.MainNotions.BlochKatoReduction.Gen.psiAt true χ' (Y.delU i ((Q.erase P).erase Pb) M σ) : (X.Ok i k)ˣ) : X.Ok i k)
      (((χ' (Multiplicative.ofAdd (spread Y i ((Q.erase P).erase Pb) M (ρ.ch i) c)) : (X.Ok i k)ˣ) : X.Ok i k) ⊗ₜ[X.O i]
        x2 c))) g =
      ∑ c, (E' c * Ξ' c g + ∑ n ∈ Finset.Icc 1 D.R.r, ((-1) ^ n * q ^ (n * (n - 1) / 2) * yv ^ n) *
        (E' c * (((((ρ.B i J b).mu x : Circle) : ℂ) ^ n)⁻¹ * (q ^ (n * ((Links.Vc D J).rank / 2)))⁻¹ *
          ∑ γ ∈ R n, Ξ' c (g * γ)))) := by
    simp only [map_sum, PqF_tmul, map_add, map_smulₛₗ, rdK_tmul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hx2]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hHk n hn, hx2]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, Formalism.MainNotions.BlochKatoReduction.Gen.psiAt, if_true, hyv, hq, hE', hΞ']
  rw [eL, eR]

  have hfib : ∑ c, E c * Ξ c g = ∑ c' : ↥H' → ZMod (X.l i ^ M), E' c' * ∑ c ∈ Finset.univ.filter
      (fun c : ↥H → ZMod (X.l i ^ M) => ∀ v : ↥H', c ⟨v.1, hsubH v.1 v.2⟩ = c' v), Ξ c g := by
    rw [← Finset.sum_fiberwise (s := Finset.univ)
      (g := fun c : ↥H → ZMod (X.l i ^ M) => fun w : ↥H' => c ⟨w.1, hsubH w.1 w.2⟩) (f := fun c => E c * Ξ c g)]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.mul_sum]
    have hfl : Finset.univ.filter (fun c : ↥H → ZMod (X.l i ^ M) => (fun w : ↥H' => c ⟨w.1, hsubH w.1 w.2⟩) = c') =
        Finset.univ.filter (fun c : ↥H → ZMod (X.l i ^ M) => ∀ v : ↥H', c ⟨v.1, hsubH v.1 v.2⟩ = c' v) :=
      Finset.filter_congr fun c _ => funext_iff
    rw [hfl]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : (fun w : ↥H' => c ⟨w.1, hsubH w.1 w.2⟩) = c' := funext (Finset.mem_filter.1 hc).2
    congr 1
    simp only [hE, hE']
    rw [hχ, ← hc']
    congr 4
    funext v
    exact GlobalTheory.T.universalChar_spread_commutes_with_restriction D N X Y hU i M (ρ.ch i) (hρ.ch i) Q ((Q.erase P).erase Pb) hQ'Q hA hA' hsubH c v.1 v.2
  have hIcc : Finset.Icc 1 (Links.Wc D J).rank = Finset.Icc 1 D.R.r := by rw [FWT.rank_Wc]
  have hX2 : ∀ c' : ↥H' → ZMod (X.l i ^ M), ∑ c ∈ Finset.univ.filter (fun c : ↥H → ZMod (X.l i ^ M) =>
      ∀ v : ↥H', c ⟨v.1, hsubH v.1 v.2⟩ = c' v), Ξ c g =
      Ξ' c' g + ∑ n ∈ Finset.Icc 1 D.R.r, ((-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) *
        ((((ρ.B i J b).mu x : Circle) : ℂ) ^ n * q ^ (n * ((Links.Vc D J).rank / 2)))⁻¹) *
        ∑ γ ∈ R n, Ξ' (c' + n • δ) (g * γ) := by
    intro c'
    have h := hXi ((T i J b).cls a) ((T i J b).coef a) c' g
    simp only [hIcc, absNorm_eq_normV] at h
    convert h using 3
  rw [hfib]
  simp only [hX2, mul_add, Finset.sum_add_distrib]
  congr 1
  have hL : ∀ c' : ↥H' → ZMod (X.l i ^ M), E' c' * ∑ n ∈ Finset.Icc 1 D.R.r, ((-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) *
      ((((ρ.B i J b).mu x : Circle) : ℂ) ^ n * q ^ (n * ((Links.Vc D J).rank / 2)))⁻¹) *
        ∑ γ ∈ R n, Ξ' (c' + n • δ) (g * γ) = ∑ n ∈ Finset.Icc 1 D.R.r, E' c' * (((-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) *
      ((((ρ.B i J b).mu x : Circle) : ℂ) ^ n * q ^ (n * ((Links.Vc D J).rank / 2)))⁻¹) *
        ∑ γ ∈ R n, Ξ' (c' + n • δ) (g * γ)) := fun c' => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun c' _ => hL c', Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.subRight (n • δ))]
  refine Finset.sum_congr rfl fun c' _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [hE'shift, mul_inv]
  ring
end GlobalTheory.DistRel
