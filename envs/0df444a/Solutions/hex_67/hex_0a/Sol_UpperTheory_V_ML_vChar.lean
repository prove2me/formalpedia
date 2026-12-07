-- Prove2me | solution 1 for UpperTheory.V.ML.vChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:10.759379+00:00
-- url     : https://prove2.me/submissions/9135703c-8642-4aa8-95fe-5b626256bbc7

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_02.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_RatPlace
import Definitions.hex_3f.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_ShaToShT
import Definitions.hex_7d.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_FrobFix
import Definitions.hex_e9.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_ZeNorm
import Definitions.hex_d2.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PrimRam
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_51.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primeq
import Definitions.hex_9d.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primmem
import Definitions.hex_46.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PrimCase
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_be.hex_86.Thm_GlobalTheory_Published_PoitouTateDuality_odd
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_ideleClassSymbol_mk
import Theorems.hex_5c.hex_b1.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_apply
import Theorems.hex_02.hex_39.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_symm_apply
import Theorems.hex_95.hex_a8.Thm_GroundTheory_Global_Cyclotomic_val_unitsPadicEquiv_apply
import Theorems.hex_62.hex_f0.Thm_GroundTheory_Global_FiniteSubfield_coe_openSubgroup
import Theorems.hex_b1.hex_34.Thm_GroundTheory_Global_FiniteSubfield_quotientGaloisEquiv_mk
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_19.hex_3c.Thm_GroundTheory_Global_IdeleClassLimit_classFieldTheory_deg
import Theorems.hex_e4.hex_07.Thm_GroundTheory_Global_IdeleClassLimit_coe_coe_kerEquiv
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_53.hex_31.Thm_GroundTheory_Global_IdeleMap_continuousIdeleMap_apply
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_07.hex_3a.Thm_GroundTheory_Global_RationalSymbol_coe_primeRat
import Theorems.hex_eb.hex_4b.Thm_GroundTheory_Global_RationalSymbol_quotientPositiveRealFactorEquiv_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_ff.hex_84.Thm_GroundTheory_Global_reciprocityMapEquiv_mk
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_f6.hex_f3.Thm_GroundTheory_Global_restrictAb_artinMap
import Theorems.hex_59.hex_10.Thm_GroundTheory_Global_restrictScalarsHom_apply
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_5d.hex_15.Thm_GroundTheory_LocalField_coe_integerEquivOfVle
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_20.hex_2a.Thm_GroundTheory_LocalField_fixingSubgroupHomeomorph_apply
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_2e.hex_58.Thm_UpperTheory_V_Bern_b_primeq
import Theorems.hex_7b.hex_35.Thm_UpperTheory_V_Bern_b_primmem
import Theorems.hex_0f.hex_e8.Thm_UpperTheory_V_Bern_den_dvd
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_76.hex_d9.Thm_UpperTheory_V_Chr_rho_eq
import Theorems.hex_8d.hex_23.Thm_UpperTheory_V_ML_count
import Theorems.hex_dd.hex_b7.Thm_UpperTheory_V_ML_exc
import Theorems.hex_d6.hex_70.Thm_UpperTheory_V_ML_ext
import Theorems.hex_a4.hex_2b.Thm_UpperTheory_V_ML_galBasic
import Theorems.hex_1e.hex_d6.Thm_UpperTheory_V_ML_primRam
import Theorems.hex_3e.hex_7e.Thm_UpperTheory_V_ML_shaToShT
import Theorems.hex_2f.hex_a1.Thm_UpperTheory_V_ML_zEval
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_symm_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.val_unitsPadicEquiv_apply
attribute [local simp] GroundTheory.Global.CyclotomicSymbol.ideleClassSymbol_mk
attribute [local simp] GroundTheory.Global.FiniteSubfield.coe_openSubgroup
attribute [local simp] GroundTheory.Global.FiniteSubfield.quotientGaloisEquiv_mk
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleClassLimit.classFieldTheory_deg
attribute [local simp] GroundTheory.Global.IdeleClassLimit.coe_coe_kerEquiv
attribute [local simp] GroundTheory.Global.IdeleClassLimit.lift_of
attribute [local simp] GroundTheory.Global.IdeleClassLimit.of_ideleClassMap
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleMap.continuousIdeleMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RationalSymbol.coe_primeRat
attribute [local simp] GroundTheory.Global.RationalSymbol.quotientPositiveRealFactorEquiv_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.reciprocityMapEquiv_mk
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.restrictAb_artinMap
attribute [local simp] GroundTheory.Global.restrictScalarsHom_apply
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerEquivOfVle
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.fixingSubgroupHomeomorph_apply
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
private theorem valuation_natCast_le_one_primitive_frobenius_fixed {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (n : ℕ) :
    A.valuation (n : Ω) ≤ 1 := by
  have h := A.valuation_le_one (n : A)
  simpa using h
private theorem over_mul {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (m n : ℕ) :
    Over A (m * n) ↔ Over A m ∨ Over A n := by
  have hm := valuation_natCast_le_one_primitive_frobenius_fixed A m
  have hn := valuation_natCast_le_one_primitive_frobenius_fixed A n
  simp only [Over, Nat.cast_mul, map_mul]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have h1 : A.valuation (m : Ω) = 1 := le_antisymm hm hc.1
    have h2 : A.valuation (n : Ω) = 1 := le_antisymm hn hc.2
    rw [h1, h2, one_mul] at h
    exact lt_irrefl _ h
  · rintro (h | h)
    · calc A.valuation (m : Ω) * A.valuation (n : Ω) ≤ A.valuation (m : Ω) * 1 := mul_le_mul' le_rfl hn
        _ = A.valuation (m : Ω) := mul_one _
        _ < 1 := h
    · calc A.valuation (m : Ω) * A.valuation (n : Ω) ≤ 1 * A.valuation (n : Ω) := mul_le_mul' hm le_rfl
        _ = A.valuation (n : Ω) := one_mul _
        _ < 1 := h
private theorem over_pow {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (l k : ℕ) (h : Over A (l ^ k)) : Over A l := by
  by_contra hc
  have h1 : A.valuation (l : Ω) = 1 := le_antisymm (valuation_natCast_le_one_primitive_frobenius_fixed A l) (not_lt.mp hc)
  simp only [Over, Nat.cast_pow, map_pow, h1, one_pow] at h
  exact lt_irrefl _ h
private theorem over_pow_iff_over_of_one_le {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (l m : ℕ) (hm : 1 ≤ m) :
    Over A (l ^ m) ↔ Over A l := by
  constructor
  · exact over_pow A l m
  · intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one, over_mul]
    exact Or.inl h
private theorem over_lev {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (l f m : ℕ) (hm : 1 ≤ m) :
    Over A (ordCompl[l] f * l ^ m) ↔ Over A (f * l) := by
  have hf : f * l = ordCompl[l] f * l ^ f.factorization l * l := by
    rw [mul_comm (ordCompl[l] f), Nat.ordProj_mul_ordCompl_eq_self]
  rw [hf, over_mul A (ordCompl[l] f * l ^ f.factorization l) l, over_mul A (ordCompl[l] f) (l ^ f.factorization l),
    over_mul A (ordCompl[l] f) (l ^ m), over_pow_iff_over_of_one_le A l m hm]
  constructor
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (over_pow A l _ h)
    · exact Or.inr h
private theorem shT_congr {Ω : Type} [Field Ω] [Algebra ℚ Ω] {O W : Type} [CommRing O] [AddCommGroup W] [Module O W]
    (α : G ℚ Ω →* Oˣ) (δ : G ℚ Ω) {F F' : ℕ} (h : ∀ A : ValuationSubring Ω, Over A F ↔ Over A F') (a : O) :
    ShT W α δ F a = ShT W α δ F' a := by
  ext c
  show (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _)
  simp only [h]
private theorem isUnit_inv_sub_one_iff_isUnit_sub_one {R : Type} [CommRing R] (u : Rˣ) :
    IsUnit ((↑u⁻¹ : R) - 1) ↔ IsUnit ((u : R) - 1) := by
  have hx : ((↑u⁻¹ : R) - 1) = -(↑u⁻¹ : R) * ((u : R) - 1) := by
    rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
  rw [hx, IsUnit.mul_iff]
  exact ⟨fun h => h.2, fun h => ⟨(Units.isUnit _).neg, h⟩⟩
private theorem prim_case (hR : Rec) (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [hl : Fact l.Prime]
    (c : HV.Coef l) (h2 : l ≠ 2) (f : ℕ) [NeZero f] (ψ : DirichletCharacter c.O f) (e : ℕ) (he : 1 ≤ e)
    (hp : ψ.IsPrimitive) (ho : ¬ l ∣ orderOf ψ) (hs : ψ (-1) = (-1) ^ (e + 1)) (a : c.O)
    (ha : (a : PadicAlgCl l) = alN (e + 1) (ψ.ringHomComp c.O.val.toRingHom)) :
    Chr.V l e (Chr.dirG ℚ Ω ψ) ≤ IsDiscreteValuationRing.addVal c.O a := by
  haveI := c.dvr
  haveI := c.fin
  have hl2 : ¬ l ∣ 2 := by
    intro h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).mp h)
  obtain ⟨hram, hunr, hunit⟩ := primRam Ω l c f ψ hp ho
  have hχ : ∀ A : ValuationSubring Ω, ¬ Over A l → ∀ g ∈ Ine A, chiO ℚ Ω l c.O g = 1 := by
    intro A hA g hg
    have hk := (places ℚ Ω l A).2.2.2 hA hg
    rw [MonoidHom.mem_ker] at hk
    simp [chiO, hk]
  have hαg : ∀ g, chiO ℚ Ω l c.O g = 1 →
      (Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ g = (Chr.dirG ℚ Ω ψ g)⁻¹ := by
    intro g hg
    simp [Chr.Psi, hg]
  unfold Chr.V Chr.VS
  rw [Chr.rho_eq]
  by_cases hex : ∃ g, IsUnit ((((Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ g : c.Oˣ) : c.O) - ((chiO ℚ Ω l c.O g : c.Oˣ) : c.O))
  · have hfacts := dvrFacts l c.O
    have hlnu : ¬ IsUnit (l : c.O) := by
      rintro ⟨u, hu⟩
      have h0 := IsDiscreteValuationRing.addVal_eq_zero_of_unit u
      rw [hu, ← hfacts.2.2.2.2.2.2.2.1] at h0
      exact hfacts.2.2.2.2.2.1 h0
    obtain ⟨m₁, b₁, hNZ₁, σ₁, hD₁, -, -, -, -⟩ := zEval Ω l c h2 f ψ e he hp hs hex a ha 1 one_ne_zero
    obtain ⟨δ, hδ⟩ := (galBasic Ω (f / l ^ f.factorization l * l ^ m₁) (NeZero.ne _)).2.2.2.1 (-1)
    have hodd := hD₁.odd δ hδ
    have hδu : IsUnit ((((Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ δ : c.Oˣ) : c.O) - 1) := by
      have hmax : ((((Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ δ : c.Oˣ) : c.O) + 1) ∈ IsLocalRing.maximalIdeal c.O := by
        obtain ⟨k, hk⟩ := hodd
        rw [hk, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        apply hlnu
        have hpow : IsUnit ((l : c.O) ^ m₁) := isUnit_of_mul_isUnit_left hu
        exact (isUnit_pow_iff (by have := hD₁.pos; omega)).mp hpow
      by_contra hnu
      have h2m : ((((Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ δ : c.Oˣ) : c.O) - 1) ∈ IsLocalRing.maximalIdeal c.O :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hsub := Ideal.sub_mem _ hmax h2m
      rw [show ((((Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ δ : c.Oˣ) : c.O) + 1) -
          ((((Chr.Psi l e (Chr.dirG ℚ Ω ψ))⁻¹ δ : c.Oˣ) : c.O) - 1) = ((2 : ℕ) : c.O) by push_cast; ring] at hsub
      exact (IsLocalRing.mem_maximalIdeal _).mp hsub (hfacts.2.2.2.2.2.2.2.2 2 hl2)
    refine shaToShT Ω l c.O _ δ hδu (f * l) (Nat.mul_ne_zero (NeZero.ne f) hl.out.ne_zero) ?_ ?_ _ ?_
    · intro A hA g hg
      rw [over_mul, not_or] at hA
      rw [hαg g (hχ A hA.2 g hg), hunr A hA.1 g hg, inv_one]
    · intro A hA hAl
      have hf : Over A f := by
        rcases (over_mul A f l).mp hA with h | h
        · exact h
        · exact absurd h hAl
      obtain ⟨g, hg, hu⟩ := hram A hf
      refine ⟨g, hg, ?_⟩
      rw [hαg g (hχ A hAl g hg), isUnit_inv_sub_one_iff_isUnit_sub_one]
      exact hu
    · intro a₀ ha₀
      obtain ⟨m, b, hNZ, σ, hD, hb, hσ, hdiv, hza⟩ := zEval Ω l c h2 f ψ e he hp hs hex a ha a₀ ha₀
      have hc := count hR Ω l c.O (f / l ^ f.factorization l) m _ b _ hD hb δ hδu σ hσ a₀ hdiv
      rw [shT_congr _ δ (F' := f * l) (fun A => over_lev A l f m hD.pos)] at hc
      exact hc.trans (IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hza)
  · push_neg at hex
    rw [exc Ω l c.O h2 _ hex ?_, Module.length_bot]
    · exact zero_le
    · intro A hA g hg
      rw [hαg g (hχ A hA g hg)]
      by_contra hne
      have h1 : Chr.dirG ℚ Ω ψ g ≠ 1 := fun h => hne (by rw [h, inv_one])
      have hx := hex g
      rw [hαg g (hχ A hA g hg), hχ A hA g hg, Units.val_one, isUnit_inv_sub_one_iff_isUnit_sub_one] at hx
      exact hx (hunit g h1)
private theorem lev_case (hR : Rec) (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [hl : Fact l.Prime]
    (c : HV.Coef l) (h2 : l ≠ 2) (f N : ℕ) [NeZero f] [NeZero N] (h : f ∣ N) (φ : DirichletCharacter c.O f) (e : ℕ)
    (he : 1 ≤ e) (hp : φ.IsPrimitive) (ho : ¬ l ∣ orderOf (DirichletCharacter.changeLevel h φ))
    (hs : DirichletCharacter.changeLevel h φ (-1) = (-1) ^ (e + 1)) (a : c.O)
    (ha : (a : PadicAlgCl l) = alN (e + 1) ((DirichletCharacter.changeLevel h φ).ringHomComp c.O.val.toRingHom)) :
    Chr.V l e (Chr.dirG ℚ Ω (DirichletCharacter.changeLevel h φ)) ≤ IsDiscreteValuationRing.addVal c.O a := by
  haveI := c.dvr
  haveI := c.fin
  have hG : Chr.dirG ℚ Ω (DirichletCharacter.changeLevel h φ) = Chr.dirG ℚ Ω φ := by
    unfold Chr.dirG
    rw [DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_assoc, (Chr.clsFacts ℚ Ω N).2.1 f h]
  have ho' : ¬ l ∣ orderOf φ := by
    rwa [orderOf_injective _ (DirichletCharacter.changeLevel_injective h) φ] at ho
  have hs' : φ (-1) = (-1) ^ (e + 1) := by
    have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := φ) h (a := -1) isCoprime_one_left.neg_left
    push_cast at hc
    rw [← hc]
    exact hs
  have hrc : (DirichletCharacter.changeLevel h φ).ringHomComp c.O.val.toRingHom =
      DirichletCharacter.changeLevel h (φ.ringHomComp c.O.val.toRingHom) := by
    ext u
    simp [MulChar.ringHomComp_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hmem : alN (e + 1) (φ.ringHomComp c.O.val.toRingHom) ∈ c.O :=
    (Bern.b_primmem (e + 1) (φ.ringHomComp c.O.val.toRingHom)).2.1 c.O.toSubring
      (fun u => by simp [MulChar.ringHomComp_apply])
  obtain ⟨k, hk⟩ := Bern.den_dvd h (e + 1)
  have hdvd : (⟨_, hmem⟩ : c.O) ∣ a := by
    refine ⟨(k : c.O), Subtype.ext ?_⟩
    rw [ha, hrc]
    simp only [alN, ((Bern.b_primeq (e + 1) (φ.ringHomComp c.O.val.toRingHom)).2 N h).1, hk]
    push_cast
    ring
  have hP := prim_case hR Ω l c h2 f φ e he hp ho' hs' ⟨_, hmem⟩ rfl
  rw [hG]
  exact hP.trans (IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdvd)
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
namespace UpperTheory.V.ML
theorem _root_.solution :
    Rec → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : HV.Coef l), l ≠ 2 → ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter c.O N) (e : ℕ), 1 ≤ e → ¬ l ∣ orderOf ψ → ψ (-1) = (-1) ^ (e + 1) →
    ∀ a : c.O, (a : PadicAlgCl l) = alN (e + 1) (ψ.ringHomComp c.O.val.toRingHom) → Chr.V l e (Chr.dirG ℚ Ω ψ) ≤ IsDiscreteValuationRing.addVal c.O a := by
  intro hR Ω _ _ _ l _ c h2 N _ ψ e he ho hs a ha
  haveI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have key := lev_case hR Ω l c h2 ψ.conductor N ψ.conductor_dvd_level ψ.primitiveCharacter e he
    ψ.primitiveCharacter_isPrimitive
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at key
  exact key ho hs a ha
end UpperTheory.V.ML
