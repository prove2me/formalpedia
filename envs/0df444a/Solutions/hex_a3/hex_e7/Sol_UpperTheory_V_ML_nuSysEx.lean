-- Prove2me | solution 1 for UpperTheory.V.ML.nuSysEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:59.100741+00:00
-- url     : https://prove2.me/submissions/447357ee-456d-4bbd-a860-49c71b7d239b

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_ad.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceEmb
import Definitions.hex_cc.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_SysOfLax
import Definitions.hex_3c.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_DerInv
import Definitions.hex_1b.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_DerBasic
import Definitions.hex_e5.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_KolEx
import Definitions.hex_00.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_KolHom
import Definitions.hex_fe.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_KolUnr
import Definitions.hex_a3.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_KolStep
import Definitions.hex_4d.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_KolInit
import Definitions.hex_6b.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_HasOrdP
import Definitions.hex_54.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_ZSumPKey
import Definitions.hex_78.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_ValAddSmul
import Definitions.hex_77.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IneTau
import Definitions.hex_bb.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IneRad
import Definitions.hex_d7.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_AdmProd
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_a9.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_NuSysEx
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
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
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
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
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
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
import Theorems.hex_a7.hex_0f.Thm_UpperTheory_V_B3_GenLe_map
import Theorems.hex_d5.hex_4c.Thm_UpperTheory_V_B5_InPow_mul
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_2f.hex_8f.Thm_UpperTheory_V_ML_derBasic
import Theorems.hex_46.hex_59.Thm_UpperTheory_V_ML_derInv
import Theorems.hex_a4.hex_2b.Thm_UpperTheory_V_ML_galBasic
import Theorems.hex_73.hex_a4.Thm_UpperTheory_V_ML_hasOrdP
import Theorems.hex_ab.hex_80.Thm_UpperTheory_V_ML_ineRad
import Theorems.hex_e0.hex_64.Thm_UpperTheory_V_ML_ineTau
import Theorems.hex_8b.hex_a6.Thm_UpperTheory_V_ML_isCrys_isDR_prod
import Theorems.hex_87.hex_94.Thm_UpperTheory_V_ML_kolEx
import Theorems.hex_9e.hex_f1.Thm_UpperTheory_V_ML_kolHom
import Theorems.hex_df.hex_bd.Thm_UpperTheory_V_ML_kolInit
import Theorems.hex_2a.hex_f4.Thm_UpperTheory_V_ML_kolStep
import Theorems.hex_92.hex_3f.Thm_UpperTheory_V_ML_kolUnr
import Theorems.hex_8c.hex_c0.Thm_UpperTheory_V_ML_laxEx
import Theorems.hex_f0.hex_81.Thm_UpperTheory_V_ML_nuIs
import Theorems.hex_64.hex_d5.Thm_UpperTheory_V_ML_placeBasic
import Theorems.hex_cc.hex_31.Thm_UpperTheory_V_ML_sysOfLax
import Theorems.hex_59.hex_bf.Thm_UpperTheory_V_ML_zSumP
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
private theorem exists_cycZ_eq_add_pow_mul_of_pows (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (m k : ℕ) (g : G ℚ Ω) (hg : Pows (l ^ m) k g) : ∃ e : ℤ_[l], (cycZ ℚ Ω l g : ℤ_[l]) = k + (l : ℤ_[l]) ^ m * e := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  haveI : NeZero (l : Ω) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ m)
  have h1 := cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (G ℚ Ω) Ω g) ζ hζ.pow_eq_one
  have h2 := hg ζ hζ.pow_eq_one
  have h3 : ζ ^ k = ζ ^ ((PadicInt.toZModPow m (cycZ ℚ Ω l g : ℤ_[l])).val) := h2.symm.trans h1
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨l ^ m, pow_pos (Fact.out : l.Prime).pos m, hζ.pow_eq_one⟩
  rw [hfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at h3
  have h4 : (k : ZMod (l ^ m)) = PadicInt.toZModPow m (cycZ ℚ Ω l g : ℤ_[l]) := by
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow m (cycZ ℚ Ω l g : ℤ_[l])), ZMod.natCast_eq_natCast_iff]
    exact h3
  have h5 : (cycZ ℚ Ω l g : ℤ_[l]) - k ∈ RingHom.ker (PadicInt.toZModPow (p := l) m) := by
    rw [RingHom.mem_ker, map_sub, ← h4, map_natCast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h5
  obtain ⟨e, he⟩ := h5
  exact ⟨e, by rw [← he]; ring⟩
private theorem isUnit_add_pow_mul_of_isUnit_of_one_le (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (m : ℕ) (hm : 1 ≤ m) (u y : O) (hu : IsUnit u) : IsUnit (u + (l : O) ^ m * y) := by
  by_contra h
  have hl : (l : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hlu
    have h1 : IsUnit (algebraMap ℤ_[l] O (l : ℤ_[l])) := by rwa [map_natCast]
    have h2 := (isUnit_map_iff (algebraMap ℤ_[l] O) _).mp h1
    rw [PadicInt.isUnit_iff, PadicInt.norm_p] at h2
    have h3 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    have h4 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h3
    rw [h2] at h4
    exact lt_irrefl _ h4
  have h1 : u + (l : O) ^ m * y ∈ IsLocalRing.maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h
  have h5 : (l : O) ^ m * y ∈ IsLocalRing.maximalIdeal O := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one, mul_assoc]
    exact Ideal.mul_mem_right _ _ hl
  have h6 : u ∈ IsLocalRing.maximalIdeal O := by
    have := Ideal.sub_mem _ h1 h5
    simpa using this
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h6
  exact h6 hu
private theorem intCast_smul_eq_of_zmod_eq_of_nsmul_eq_zero (O W : Type) [CommRing O] [AddCommGroup W] [Module O W] (N : ℕ) (v : W) (hv : N • v = 0) (z₁ z₂ : ℤ) (h : (z₁ : ZMod N) = z₂) : (z₁ : O) • v = (z₂ : O) • v := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨j, hj⟩ := h
  rw [← sub_eq_zero, ← sub_smul, ← Int.cast_sub, ← neg_sub, hj]
  rw [Int.cast_neg, neg_smul, neg_eq_zero, Int.cast_mul, mul_comm, mul_smul, Int.cast_natCast, Nat.cast_smul_eq_nsmul, hv, smul_zero]
private theorem isUnit_natCast_of_not_dvd' (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (n : ℕ) (h : ¬ l ∣ n) : IsUnit (n : O) := by
  have h1 : IsUnit (n : ℤ_[l]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (((Fact.out : l.Prime).coprime_iff_not_dvd).mpr h))
  simpa using h1.map (algebraMap ℤ_[l] O)
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
namespace UpperTheory.V.ML
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (N₀ m F r b : ℕ) [NeZero F] (α : G ℚ Ω →* Oˣ), Dat l N₀ m F α → r.Prime → r ≡ 1 [MOD F] → b < F →
    ∀ A₀ : ValuationSubring Ω, Over A₀ r → ∀ σ : (ZMod F)ˣ → G ℚ Ω, (∀ t, Lifts F t (σ t)) → ∀ w : QO l O, (l ^ m) • w = 0 →
    ∃ ν : List ℕ → G ℚ Ω → QO l O, NuSys l (l ^ m) F r (dualChar l α) A₀ (zVal α σ b • w) ν := by
  intro Ω _ _ _ l _ O _ _ _ _ _ N₀ m F r b _ α hD hr hrF hb A₀ hA₀ σ hσ w hw
  classical
  obtain ⟨hl2, hcop, hm, hF, htriv, hodd, ⟨g0, hg0⟩⟩ := hD
  have hl : l.Prime := Fact.out
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  haveI : NeZero (l : Ω) := ⟨by exact_mod_cast hl.ne_zero⟩
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hMF : l ^ m ∣ F := hF ▸ dvd_mul_left _ _
  have hF0 : F ≠ 0 := NeZero.ne F
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ m)
  obtain ⟨a0, ha0⟩ := (galBasic Ω (l ^ m) (pow_ne_zero _ hl.ne_zero)).2.2.2.2.1 g0
  have hPows : Pows (l ^ m) (a0 : ZMod (l ^ m)).val g0 := ha0
  obtain ⟨e0, he0⟩ := exists_cycZ_eq_add_pow_mul_of_pows Ω l m _ g0 hPows
  obtain ⟨X, s, hLax, hOrd⟩ := laxEx Ω l F r b hl hr hrF hb A₀ hA₀
  have hSys := sysOfLax Ω l N₀ m F r _ hl hl2 hcop hm hF X s hLax g0 hPows
  let τ : ℕ → G ℚ Ω := fun q => if h : q.Prime then Classical.choose (ineTau Ω q h).2 else 1
  have hτ : ∀ q, q.Prime → IsTau q (τ q) := by
    intro q hq
    simp only [τ, dif_pos hq]
    exact Classical.choose_spec (ineTau Ω q hq).2
  have hkol : ∀ L, AdmL l F r L → ∃ κ : G ℚ Ω → ZMod (l ^ m), IsKol (l ^ m) F L.prod ζ g0 (a0 : ZMod (l ^ m)).val (der τ L ((fun d => opP g0 (a0 : ZMod (l ^ m)).val (X d) ^ (2 * N₀ * d)) L.prod)) κ := by
    intro L hL
    obtain ⟨hAdm, hprod0, -, -⟩ := isCrys_isDR_prod l F r L hL
    have hD := derBasic Ω (F * L.prod) r (mul_ne_zero hF0 hprod0) τ L _ (hSys.ne _ hAdm) (hSys.fix _ hAdm)
    exact kolEx Ω (l ^ m) F L.prod _ (mul_ne_zero hF0 hprod0) ζ hζ g0 hPows _ hD.1 hD.2.1
      (derInv Ω l (l ^ m) F r hF0 hMF _ _ hSys τ L hL (fun q hq => hτ q (hL.2 q hq).1))
  let κ : List ℕ → G ℚ Ω → ZMod (l ^ m) := fun L => if h : AdmL l F r L then Classical.choose (hkol L h) else 0
  have hκ : ∀ L (h : AdmL l F r L), IsKol (l ^ m) F L.prod ζ g0 (a0 : ZMod (l ^ m)).val (der τ L ((fun d => opP g0 (a0 : ZMod (l ^ m)).val (X d) ^ (2 * N₀ * d)) L.prod)) (κ L) := by
    intro L h
    simp only [κ, dif_pos h]
    exact Classical.choose_spec (hkol L h)
  have hchiO : ∀ (g : G ℚ Ω) (k : ℕ), Pows (l ^ m) k g → ∃ e : O, ((chiO ℚ Ω l O g : Oˣ) : O) = k + (l : O) ^ m * e := by
    intro g k hg
    obtain ⟨e, he⟩ := exists_cycZ_eq_add_pow_mul_of_pows Ω l m k g hg
    refine ⟨algebraMap ℤ_[l] O e, ?_⟩
    show algebraMap ℤ_[l] O (cycZ ℚ Ω l g : ℤ_[l]) = _
    rw [he, map_add, map_mul, map_pow, map_natCast, map_natCast]
  have hβ : ∀ g ∈ fixMu ℚ Ω F, ((l ^ m : ℕ) : O) ∣ ((dualChar l α g : Oˣ) : O) - 1 := by
    intro g hg
    have hP : Pows (l ^ m) 1 g := by
      intro y hy
      rw [pow_one]
      exact ((galBasic Ω F hF0).2.2.2.2.2.2.2.2.1 (l ^ m) hMF) hg y hy
    obtain ⟨e, he⟩ := hchiO g 1 hP
    obtain ⟨c, hc⟩ := htriv g hg
    have hinv : ((α g)⁻¹ : Oˣ) * (α g : O) = 1 := Units.inv_mul _
    refine ⟨((α g)⁻¹ : Oˣ) * (e - c), ?_⟩
    show ((chiO ℚ Ω l O g : Oˣ) : O) * ((α g)⁻¹ : Oˣ) - 1 = _
    rw [he, Nat.cast_pow, Nat.cast_one]
    linear_combination hinv - (((α g)⁻¹ : Oˣ) : O) * hc
  refine ⟨fun L => nu (dualChar l α) σ w (κ L), ⟨?_, ?_, ?_⟩⟩
  · intro L hL
    obtain ⟨hAdm, hprod0, -, -⟩ := isCrys_isDR_prod l F r L hL
    have hD := derBasic Ω (F * L.prod) r (mul_ne_zero hF0 hprod0) τ L _ (hSys.ne _ hAdm) (hSys.fix _ hAdm)
    have hK := hκ L hL
    have hH := kolHom Ω (l ^ m) F L.prod _ (mul_ne_zero hF0 hprod0) hMF ζ hζ g0 hPows _ hD.1 hD.2.1 (κ L) hK
    have hU := kolUnr Ω (l ^ m) F L.prod r _ (mul_ne_zero hF0 hprod0) hMF ζ hζ g0 hPows _ hD.1 hD.2.1
      (hD.2.2.2.1 (hSys.unit _ hAdm)) (κ L) hK
    exact nuIs Ω O (QO l O) (l ^ m) F (F * r * L.prod) ⟨r * L.prod, by ring⟩ (dualChar l α) hβ σ hσ w hw
      (κ L) hH.1 hH.2.1 hU
  · intro q L hqL A hA φ hφ
    have hq : q.Prime := (hqL.2 q List.mem_cons_self).1
    have hL : AdmL l F r L :=
      ⟨(List.nodup_cons.mp hqL.1).2, fun p hp => hqL.2 p (List.mem_cons_of_mem _ hp)⟩
    obtain ⟨hAdmq, -, -, -⟩ := isCrys_isDR_prod l F r (q :: L) hqL
    rw [List.prod_cons] at hAdmq
    have hcopq : ¬ l ∣ q * s L.prod q := hSys.cop L.prod q hq hAdmq
    have hUn : IsUnit (((-((q * s L.prod q : ℕ) : ℤ) : ℤ) : O)) := by
      rw [Int.cast_neg, IsUnit.neg_iff, Int.cast_natCast]
      exact isUnit_natCast_of_not_dvd' l O _ hcopq
    obtain ⟨b0, -, hb0⟩ := (hτ q hq).2
    obtain ⟨t, htI, ht⟩ := (ineTau Ω q hq).1 A hA b0
    refine ⟨t, htI, hUn.unit, ?_⟩
    simp only [nu, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro c _
    have pb := (placeBasic Ω).2.2.2.2.2.2.2.2.2 A (σ c)⁻¹
    have hA' : Over ((σ c)⁻¹ • A) q := by
      have h1 := (pb.2.2.2.1 (q : Ω)).mpr hA
      rwa [map_natCast] at h1
    have hI' : (σ c)⁻¹ * t * σ c ∈ Ine ((σ c)⁻¹ • A) := by
      rw [pb.2.1]
      simpa [mul_assoc] using htI
    have hφ' : IsFrob ((σ c)⁻¹ • A) q ((σ c)⁻¹ * φ * σ c) := by
      rw [pb.2.2.1]
      simpa [mul_assoc] using hφ
    have ht' : ∀ y : Ω, y ^ q = 1 → ((σ c)⁻¹ * t * σ c) y = (τ q) y := by
      intro y hy
      have hcomm := (galBasic Ω q hq.ne_zero).2.2.2.2.2.1 y (fun g hg => hg y hy) t (σ c)
      have hback : (σ c)⁻¹ (σ c (t y)) = t y := by
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hcomm, hback]
      exact (ht y hy).trans (hb0 y hy).symm
    have key := kolStep Ω l (l ^ m) F r _ hF0 hMF hr ζ hζ g0 hPows _ _ hSys τ q L hqL
      (fun p hp => hτ p (hqL.2 p hp).1) (κ L) (κ (q :: L)) (hκ L hL) (hκ (q :: L) hqL)
      ((σ c)⁻¹ • A) hA' _ hI' ht' _ hφ'
    rw [key]
    have hv : (l ^ m) • ((((dualChar l α) (σ c) : Oˣ) : O) • w) = 0 := by
      rw [smul_comm, hw, smul_zero]
    generalize ((((dualChar l α) (σ c) : Oˣ) : O) • w) = v at hv ⊢
    generalize κ L ((σ c)⁻¹ * φ * σ c) = k
    rw [IsUnit.unit_spec, ← Nat.cast_smul_eq_nsmul O, ← Nat.cast_smul_eq_nsmul O, smul_smul]
    have h3 := intCast_smul_eq_of_zmod_eq_of_nsmul_eq_zero O _ (l ^ m) v hv
      (((-(((q * s L.prod q : ℕ) : ZMod (l ^ m)) * k)).val : ℕ) : ℤ)
      (-((q * s L.prod q : ℕ) : ℤ) * (k.val : ℤ)) (by push_cast; simp)
    push_cast at h3 ⊢
    exact h3
  · have hL0 : AdmL l F r [] := ⟨List.nodup_nil, fun p hp => absurd hp List.not_mem_nil⟩
    obtain ⟨hAdm1, -, -, -⟩ := isCrys_isDR_prod l F r [] hL0
    have hx0 := hSys.ne _ hAdm1
    have hxfix := hSys.fix _ hAdm1
    have hK0 := hκ [] hL0
    simp only [List.prod_nil] at hAdm1 hx0 hxfix hK0
    have hrcop : r.Coprime F := by
      have := hrF.gcd_eq
      rw [Nat.gcd_one_left] at this
      exact this
    have hMr : (l ^ m).Coprime r := (Nat.Coprime.coprime_dvd_right hMF hrcop).symm
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (r : Ω) (pow_pos hl.pos m)
    obtain ⟨t, htI, htρ⟩ := ineRad Ω r (l ^ m) hr hMr A₀ hA₀ ρ ζ hρ hζ.pow_eq_one
    obtain ⟨d, hd⟩ := (galBasic Ω F hF0).2.2.2.2.1 g0
    have hO := hasOrdP Ω F r (a0 : ZMod (l ^ m)).val hr.ne_zero A₀ (X 1) _ hOrd
    have hO1 := hO.1 d g0 hd
    have hO2 := ((hasOrdP Ω F r (a0 : ZMod (l ^ m)).val hr.ne_zero A₀ _ _ hO1).2 (2 * N₀ * 1))
    have hO3 := ((hasOrdP Ω F r (a0 : ZMod (l ^ m)).val hr.ne_zero A₀ _ _ hO2).1 d g0 hd)
    have hinit := kolInit Ω (l ^ m) F r (a0 : ZMod (l ^ m)).val hMF hr hrcop ζ hζ g0 hPows _ hx0
      (by simpa using hxfix) (κ []) hK0 A₀ hA₀ _ hO3 ρ hρ t htI htρ
    obtain ⟨e1, he1⟩ := hchiO g0 _ hPows
    have hU1 : IsUnit (((α g0 : Oˣ) : O) - (((a0 : ZMod (l ^ m)).val : ℕ) : O)) := by
      have heq : ((α g0 : Oˣ) : O) - (((a0 : ZMod (l ^ m)).val : ℕ) : O) =
          (((α g0 : Oˣ) : O) - ((chiO ℚ Ω l O g0 : Oˣ) : O)) + (l : O) ^ m * e1 := by
        linear_combination he1
      rw [heq]
      exact isUnit_add_pow_mul_of_isUnit_of_one_le l O m hm _ _ hg0
    have hU2 : IsUnit (((2 * N₀ * 1 : ℕ) : ℤ) : O) := by
      rw [Int.cast_natCast]
      apply isUnit_natCast_of_not_dvd' l O
      intro hdvd
      rw [mul_one] at hdvd
      rcases (Nat.Prime.dvd_mul hl).mp hdvd with h2 | h2
      · exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2)
      · exact hl.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop.symm h2)
    have hU := (hU1.pow 2).mul hU2
    refine ⟨t, htI, hU.unit, ?_⟩
    rw [IsUnit.unit_spec]
    have hwO : ((l : O) ^ m) • w = 0 := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hw]
    have hsum : ∀ K : (ZMod F)ˣ → ℤ, (∀ (c : (ZMod F)ˣ) (σ' : G ℚ Ω), Lifts F c σ' →
        κ [] (σ'⁻¹ * t * σ') * (ZMod.castHom hMF (ZMod (l ^ m))) (c : ZMod F) = K c) →
        nu (dualChar l α) σ w (κ []) t = zSum α σ K • w := by
      intro K hK
      simp only [nu, zSum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro c _
      have hc := hK c (σ c) (hσ c)
      have hP : Pows (l ^ m) ((c : ZMod F).val) (σ c) := by
        intro y hy
        apply hσ c y
        obtain ⟨j, hj⟩ := hMF
        rw [hj, pow_mul, hy, one_pow]
      obtain ⟨e, he⟩ := hchiO (σ c) _ hP
      have hv : (l ^ m) • ((((α (σ c))⁻¹ : Oˣ) : O) • w) = 0 := by
        rw [smul_comm, hw, smul_zero]
      show (κ [] ((σ c)⁻¹ * t * σ c)).val • ((((chiO ℚ Ω l O (σ c)) * (α (σ c))⁻¹ : Oˣ) : O) • w) = _
      have hz : ((l : O) ^ m * e) • ((((α (σ c))⁻¹ : Oˣ) : O) • w) = 0 := by
        rw [mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul O (l ^ m), hv, smul_zero]
      rw [Units.val_mul, mul_smul, he, add_smul, hz, add_zero]
      rw [← Nat.cast_smul_eq_nsmul O, smul_smul]
      have h3 := intCast_smul_eq_of_zmod_eq_of_nsmul_eq_zero O _ (l ^ m) _ hv (((κ [] ((σ c)⁻¹ * t * σ c)).val : ℤ) * ((c : ZMod F).val : ℤ)) (K c)
        (by rw [← hc, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val])
      push_cast at h3
      exact h3.trans (mul_smul _ _ _).symm
    rw [hsum _ hinit]
    have zp := fun k => zSumP Ω O F (a0 : ZMod (l ^ m)).val ((l : O) ^ m) α htriv σ hσ k
    obtain ⟨j1, hj1⟩ := (zp (fun t : (ZMod F)ˣ => th F b ↑t)).1 d g0 hd
    have h2 := (zp (fun t : (ZMod F)ˣ => th F b ↑(t * d) - ↑(a0 : ZMod (l ^ m)).val * th F b ↑t)).2
      ((2 * N₀ * 1 : ℕ) : ℤ)
    obtain ⟨j3, hj3⟩ := (zp (fun t : (ZMod F)ˣ => ((2 * N₀ * 1 : ℕ) : ℤ) *
      (th F b ↑(t * d) - ↑(a0 : ZMod (l ^ m)).val * th F b ↑t))).1 d g0 hd
    have E := hj3
    rw [h2] at E
    have E2 : zSum α σ (fun t : (ZMod F)ˣ => ((2 * N₀ * 1 : ℕ) : ℤ) * (th F b ↑(t * d * d) -
        ↑(a0 : ZMod (l ^ m)).val * th F b ↑(t * d)) - ↑(a0 : ZMod (l ^ m)).val *
        (((2 * N₀ * 1 : ℕ) : ℤ) * (th F b ↑(t * d) - ↑(a0 : ZMod (l ^ m)).val * th F b ↑t))) =
        (((α g0 : Oˣ) : O) - (((a0 : ZMod (l ^ m)).val : ℕ) : O)) ^ 2 * (((2 * N₀ * 1 : ℕ) : ℤ) : O) *
          zVal α σ b + (l : O) ^ m * ((((α g0 : Oˣ) : O) - (((a0 : ZMod (l ^ m)).val : ℕ) : O)) *
          (((2 * N₀ * 1 : ℕ) : ℤ) : O) * j1 + j3) := by
      linear_combination E + (((α g0 : Oˣ) : O) - (((a0 : ZMod (l ^ m)).val : ℕ) : O)) * (((2 * N₀ * 1 : ℕ) : ℤ) : O) * hj1
    show zSum α σ (fun t : (ZMod F)ˣ => ((2 * N₀ * 1 : ℕ) : ℤ) * (th F b ↑(t * d * d) -
        ↑(a0 : ZMod (l ^ m)).val * th F b ↑(t * d)) - ↑(a0 : ZMod (l ^ m)).val *
        (((2 * N₀ * 1 : ℕ) : ℤ) * (th F b ↑(t * d) - ↑(a0 : ZMod (l ^ m)).val * th F b ↑t))) • w = _
    rw [E2, add_smul, mul_comm ((l : O) ^ m) _, mul_smul _ ((l : O) ^ m), hwO, smul_zero, add_zero, mul_smul]
end UpperTheory.V.ML
