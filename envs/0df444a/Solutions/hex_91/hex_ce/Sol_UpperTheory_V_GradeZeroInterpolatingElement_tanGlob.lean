-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.tanGlob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:21.885082+00:00
-- url     : https://prove2.me/submissions/ef0dfd30-aba2-4952-9c4c-c508af99133f

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpWApply
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_3a.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_Minkowski
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_00.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TanGlob
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_ideleClassSymbol_mk
import Theorems.hex_5c.hex_b1.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_apply
import Theorems.hex_02.hex_39.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_symm_apply
import Theorems.hex_95.hex_a8.Thm_GroundTheory_Global_Cyclotomic_val_unitsPadicEquiv_apply
import Theorems.hex_62.hex_f0.Thm_GroundTheory_Global_FiniteSubfield_coe_openSubgroup
import Theorems.hex_b1.hex_34.Thm_GroundTheory_Global_FiniteSubfield_quotientGaloisEquiv_mk
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_19.hex_3c.Thm_GroundTheory_Global_IdeleClassLimit_classFieldTheory_deg
import Theorems.hex_e4.hex_07.Thm_GroundTheory_Global_IdeleClassLimit_coe_coe_kerEquiv
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def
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
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_85.hex_b5.Thm_GroundTheory_Global_divisorSum_bot
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_13.hex_f0.Thm_GroundTheory_Global_idealDivisors_bot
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
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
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
import Theorems.hex_2b.hex_b3.Thm_GroundTheory_LocalField_FormalGroup_Hom_neg_apply
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective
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
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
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
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a7.hex_0f.Thm_UpperTheory_V_B3_GenLe_map
import Theorems.hex_cc.hex_09.Thm_UpperTheory_V_B3_minkowski
import Theorems.hex_7d.hex_1c.Thm_UpperTheory_V_B5_InPow_zero
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_15.hex_7a.Thm_UpperTheory_V_GradeZeroInterpolatingElement_coPt
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_GradeZeroInterpolatingElement_facts
import Theorems.hex_ba.hex_8e.Thm_UpperTheory_V_GradeZeroInterpolatingElement_ptIn
import Theorems.hex_76.hex_b6.Thm_UpperTheory_V_GradeZeroInterpolatingElement_tanLz
import Theorems.hex_2f.hex_87.Thm_UpperTheory_V_GradeZeroInterpolatingElement_wt_eq_zero
import Theorems.hex_64.hex_d5.Thm_UpperTheory_V_ML_placeBasic
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_symm_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.val_unitsPadicEquiv_apply
attribute [local simp] GroundTheory.Global.CyclotomicSymbol.ideleClassSymbol_mk
attribute [local simp] GroundTheory.Global.FiniteSubfield.coe_openSubgroup
attribute [local simp] GroundTheory.Global.FiniteSubfield.quotientGaloisEquiv_mk
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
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
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.divisorSum_bot
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.idealDivisors_bot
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
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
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
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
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
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement.TangentGlobal
section Coc
variable {H K : Type} [Group H] [Field K] (θ : H →* K) (z : H → K) (hz : ∀ g h, z (g * h) = z g + θ g * z h)
include hz
private theorem coc_one : z 1 = 0 := by
  have := hz 1 1
  simpa using this
private theorem cob_conj (I J : Subgroup H) (t : H) (ht : ∀ x ∈ J, t⁻¹ * x * t ∈ I)
    (h : ∃ m, ∀ g ∈ I, z g = θ g * m - m) : ∃ m, ∀ g ∈ J, z g = θ g * m - m := by
  obtain ⟨m, hm⟩ := h
  refine ⟨θ t * m - z t, fun x hx => ?_⟩
  have h1 := hm _ (ht x hx)
  have h2 := hz t (t⁻¹ * x * t)
  have h3 : θ t * θ (t⁻¹ * x * t) = θ x * θ t := by rw [← map_mul, ← map_mul]; congr 1; group
  rw [show t * (t⁻¹ * x * t) = x * t by group, hz, h1] at h2
  linear_combination h2 + m * h3
private theorem cob_fin [CharZero K] (I U : Subgroup H) (hU : U.index ≠ 0) (h : ∀ g ∈ I, g ∈ U → z g = 0) :
    ∃ m, ∀ g ∈ I, z g = θ g * m - m := by
  have key : ∀ x ∈ I, θ x = 1 → z x = 0 := fun x hx h1 => by
    obtain ⟨n, hn, -, hxn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hU x
    have hp : ∀ k : ℕ, z (x ^ k) = k * z x := fun k => by
      induction k with
      | zero => simp [coc_one θ z hz]
      | succ k ih => rw [pow_succ', hz, ih, h1]; push_cast; ring
    have := h _ (pow_mem hx n) hxn
    rw [hp] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  by_cases h1 : ∀ s ∈ I, θ s = 1
  · exact ⟨0, fun g hg => by rw [key g hg (h1 g hg)]; simp⟩
  push Not at h1
  obtain ⟨s, hs, hs1⟩ := h1
  refine ⟨z s / (θ s - 1), fun g hg => ?_⟩
  have hc : θ ((s * g)⁻¹ * (g * s)) = 1 := by
    rw [map_mul, map_mul, mul_comm (θ g), ← map_mul, ← map_mul, inv_mul_cancel, map_one]
  have h2 := hz (s * g) ((s * g)⁻¹ * (g * s))
  rw [key _ (mul_mem (inv_mem (mul_mem hs hg)) (mul_mem hg hs)) hc, mul_inv_cancel_left, hz, hz] at h2
  have := sub_ne_zero.2 hs1
  field_simp
  linear_combination -h2
end Coc
private theorem cont_of_adic {Γ R K : Type} [TopologicalSpace Γ] [CommRing R] [NormedRing K] (I : Ideal R)
    (y : R →+* K) (a : ℝ) (ha1 : a < 1) (hy : ∀ n, ∀ x ∈ I ^ n, ‖y x‖ ≤ a ^ n)
    (f : Γ → R) (hf : AdicCont I f) : Continuous fun g => y (f g) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
  filter_upwards [(hf n).eventually_eq g₀] with g hg
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_le_of_lt (hy n _ (Ideal.Quotient.eq.1 hg)) hn
private theorem snd_adic {O R Γ : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing R] [Algebra O R] [IsCO O R] [TopologicalSpace Γ] (y : R →ₐ[O] DualNumber O) (f : Γ → R)
    (hf : AdicCont (maximalIdeal R) f) : AdicCont (maximalIdeal O) fun g => (y (f g)).snd := by
  have h0 : ∀ x ∈ maximalIdeal R, (y x).fst ∈ maximalIdeal O := fun x hx => by
    rw [← res_eq_zero_iff O] at hx ⊢
    exact (res_map ((TrivSqZeroExt.fstHom O O O).comp y) x).trans hx
  have h1 : ∀ n : ℕ, ∀ x ∈ maximalIdeal R ^ (n + 1), (y x).fst ∈ maximalIdeal O ^ (n + 1) ∧ (y x).snd ∈ maximalIdeal O ^ n := by
    intro n
    induction n with
    | zero => intro x hx; simpa using h0 x (by simpa using hx)
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · obtain ⟨a1, a2⟩ := ih a ha
        rw [map_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
        refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul a1 (h0 b hb), add_mem (Ideal.mul_mem_right _ _ a1) ?_⟩
        rw [pow_succ]
        exact Ideal.mul_mem_mul a2 (h0 b hb)
      · rw [map_add]
        exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  intro N
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  filter_upwards [(hf (N + 1)).eventually_eq g₀] with g hg
  have := (h1 N _ (Ideal.Quotient.eq.1 hg)).2
  rw [map_sub, TrivSqZeroExt.snd_sub] at this
  exact Ideal.Quotient.eq.2 this
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
private theorem hom_zero {K : Type} [Field K] [TopologicalSpace K] [T2Space K] (z : G ℚ Ω → K) (hc : Continuous z)
    (hz : ∀ g h, z (g * h) = z g + z h) (h : ∀ A : ValuationSubring Ω, ∀ g ∈ Ine (F := ℚ) A, z g = 0) (g : G ℚ Ω) : z g = 0 := by
  haveI : IsGalois ℚ Ω := {}
  let δ : G ℚ Ω →* Multiplicative K := MonoidHom.mk' (fun g => Multiplicative.ofAdd (z g)) fun a b => by rw [hz]; rfl
  have hcl : IsClosed (δ.ker : Set (G ℚ Ω)) := show IsClosed {g | z g = 0} from isClosed_eq hc continuous_const
  have key : δ.ker = _ := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := G ℚ Ω) ⟨δ.ker, hcl⟩
  show g ∈ δ.ker
  rw [key, Subgroup.mem_sInf]
  rintro U ⟨hU, hle⟩
  have hle' : δ.ker ≤ U := hle
  have hn : U.Normal := Subgroup.Normal.of_commutator_le _ ((Abelianization.commutator_subset_ker _).trans hle')
  rw [B3.minkowski Ω U hn hU fun B x hx => hle' (h B x hx)]
  trivial
variable {l : ℕ} [Fact l.Prime] {c : Coef l}
private theorem unr_all (D : Raw Ω c) (hD : D.Good) {K : Type} [Field K] [CharZero K] (θ : G ℚ Ω →* K) (z : G ℚ Ω → K)
    (hz : ∀ g h, z (g * h) = z g + θ g * z h) (h1 : D.UnrT z 0) (h2 : ∀ p ∈ D.Sb, ∀ g ∈ D.Ip p, g ∈ D.ψ.ker → z g = 0)
    (h3 : ∃ m, ∀ g ∈ D.Ip l, z g = θ g * m - m) (A : ValuationSubring Ω) : ∃ m, ∀ g ∈ Ine (F := ℚ) A, z g = θ g * m - m := by
  haveI : IsGalois ℚ Ω := {}
  obtain ⟨f1, -, -, -, -, -, -, -, -, -, -, f12, -⟩ := facts D hD
  obtain ⟨-, -, -, -, -, -, -, b8, -, b10⟩ := ML.placeBasic Ω
  have hI : ∀ U : Subgroup (G ℚ Ω), IsOpen (U : Set (G ℚ Ω)) → U.index ≠ 0 := fun U hU => by
    haveI : Finite (G ℚ Ω ⧸ U) := U.quotient_finite_of_isOpen hU
    exact Subgroup.index_ne_zero_of_finite
  by_cases hA : Raw.Away D.T A
  · exact cob_fin θ z hz _ _ (hI _ f12) (h1 A hA)
  simp only [Raw.Away, not_forall, not_not] at hA
  obtain ⟨p, hp, hv⟩ := hA
  have hpp : p.Prime := by
    rcases Finset.mem_insert.1 hp with rfl | hp
    exacts [Fact.out, (f1 p hp).1]
  obtain ⟨t, rfl⟩ := b8 (D.pl p) A p hpp (hD.pl_over p hpp) hv
  refine cob_conj θ z hz (D.Ip p) _ t (fun x hx => ((b10 _ t).2.1 x).1 hx) ?_
  rcases Finset.mem_insert.1 hp with rfl | hp
  exacts [h3, cob_fin θ z hz _ _ (hI _ hD.psi_open) (h2 p hp)]
private theorem ps_inv (D : Raw Ω c) (j : Fin 4) (g : G ℚ Ω) : (D.ps j g⁻¹ : c.O) * D.ps j g = 1 := by
  rw [map_inv, Units.inv_mul]
private theorem snd_eq (D : Raw Ω c) (r' : G ℚ Ω →* M4 (DualNumber c.O)) (g : G ℚ Ω) (i j : Fin 4) :
    (r' g i j).snd = zOf D r' g i j * D.ps j g := by
  rw [zOf, Matrix.of_apply, mul_assoc, ps_inv, mul_one]
private theorem snd_mul_diag {O : Type} [CommRing O] (X Y : M4 (DualNumber O)) (a b : Fin 4 → O)
    (hX : ∀ i j, (X i j).fst = Matrix.diagonal a i j) (hY : ∀ i j, (Y i j).fst = Matrix.diagonal b i j) (i j : Fin 4) :
    ((X * Y) i j).snd = a i * (Y i j).snd + (X i j).snd * b j := by
  simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, DualNumber.snd_mul, hX, hY, Matrix.diagonal_apply]
  simp [Finset.sum_add_distrib]
private theorem zOf_coc (D : Raw Ω c) (r' : G ℚ Ω →* M4 (DualNumber c.O)) (hf : ∀ g i j, (r' g i j).fst = D.r0 g i j)
    (g h : G ℚ Ω) (i j : Fin 4) :
    zOf D r' (g * h) i j = zOf D r' g i j + D.ps i g * D.ps j g⁻¹ * zOf D r' h i j := by
  have h1 := snd_mul_diag (r' g) (r' h) _ _ (hf g) (hf h) i j
  rw [← map_mul] at h1
  simp only [zOf, Matrix.of_apply, h1, mul_inv_rev, map_mul (D.ps j), Units.val_mul]
  linear_combination (r' g i j).snd * (D.ps j g⁻¹ : c.O) * ps_inv D j h
private theorem zOf_sp (D : Raw Ω c) (hD : D.Good) (r' : G ℚ Ω →* M4 (DualNumber c.O))
    (hf : ∀ g i j, (r' g i j).fst = D.r0 g i j) (hm : D.Mult r') (g : G ℚ Ω) : zOf D r' g ∈ sp4 c.O := by
  have hs : ∀ i, sgn i * sgn i = 1 := by decide
  show adj _ = -_
  funext i j
  have h1 := snd_mul_diag (adj (r' g)) (r' g) (fun i => D.ps i.rev g) _ (fun a b => by
    rw [adj_apply, TrivSqZeroExt.fst_smul, hf]
    show _ • Matrix.diagonal _ _ _ = _
    by_cases h : a = b
    · subst h
      simp [hs]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ fun e => h (Fin.rev_injective e).symm, smul_zero]) (hf g) i j
  have h2 : ((adj (r' g) * r' g) i j).snd = 0 := by
    rw [hm g, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  rw [h2, adj_apply, TrivSqZeroExt.snd_smul, snd_eq D, snd_eq D, zsmul_eq_mul] at h1
  rw [adj_apply, Matrix.neg_apply, zsmul_eq_mul]
  refine mul_left_cancel₀ ((D.ps i.rev g * D.ps j g).ne_zero) ?_
  rw [Units.val_mul]
  linear_combination -h1
private theorem zOf_adic (D : Raw Ω c) (hD : D.Good) (r' : G ℚ Ω →* M4 (DualNumber c.O)) (hr : D.PtIn _ r') (i j : Fin 4) :
    AdicCont (maximalIdeal c.O) fun g => zOf D r' g i j := by
  obtain ⟨R, _, _, _, ρ, y, -, rfl⟩ := hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, f11, -⟩ := facts D hD
  intro N
  have h1 := snd_adic y _ (ρ.cont i j) N
  have h2 := (f11 j N).comp_continuous continuous_inv
  simp only [zOf, Matrix.of_apply, map_mul]
  exact h1.comp₂ h2 fun a b => a * b
private theorem zOf_tan (D : Raw Ω c) (hD : D.Good) (r' : G ℚ Ω →* M4 (DualNumber c.O)) (hr : D.PtIn _ r')
    (hf : ∀ g i j, (r' g i j).fst = D.r0 g i j) (w : ℤ × ℤ) (hw : ∀ g i j, wt i j ≠ w → (r' g i j).snd = 0) :
    (fun g : D.Gp l => zOf D r' g) ∈ D.tanSet l (fun _ _ _ ρ => D.eqL ρ) w := by
  obtain ⟨p1, -, -, p4, -⟩ := ptIn D hD _ r' hr
  refine ⟨fun g => ⟨zOf_sp D hD r' hf p1 g, ?_⟩, fun i j N => (zOf_adic D hD r' hr i j N).comp_continuous continuous_subtype_val,
    _, p4, fun g i j => ⟨hf g i j, ?_⟩⟩
  · simp only [SetLike.mem_coe, Submodule.mem_iInf]
    intro i j h
    show (r' g i j).snd * _ = 0
    rw [hw _ _ _ h, zero_mul]
  · rw [show D.r0 g = Matrix.diagonal fun i => (D.ps i g : c.O) from rfl, Matrix.mul_diagonal]
    exact snd_eq D r' g i j
private theorem zOf_unr (D : Raw Ω c) (hD : D.Good) (r' : G ℚ Ω →* M4 (DualNumber c.O)) (hr : D.PtIn _ r') (i j : Fin 4) :
    (Continuous fun g => (zOf D r' g i j : PadicAlgCl l)) ∧ D.UnrT (fun g => (zOf D r' g i j : PadicAlgCl l)) 0 ∧
      ∀ p ∈ D.Sb, ∀ g ∈ D.Ip p, g ∈ D.ψ.ker → (zOf D r' g i j : PadicAlgCl l) = 0 := by
  obtain ⟨-, p2, -, -, p5, -⟩ := ptIn D hD _ r' hr
  have h0 : ∀ g, r' g = 1 → (zOf D r' g i j : PadicAlgCl l) = 0 := fun g h => by
    rw [zOf, Matrix.of_apply, h, Matrix.one_apply]
    split_ifs <;> simp
  obtain ⟨-, a, ha1, -, hy⟩ := (coPt c c.O).1 (IsScalarTower.toAlgHom c.O c.O (PadicAlgCl l))
  exact ⟨cont_of_adic _ (algebraMap c.O (PadicAlgCl l)) a ha1 hy _ (zOf_adic D hD r' hr i j),
    fun A hA g hg h1 => h0 g (p2 A hA g hg h1), fun p hp g hg h1 => h0 g ((p5 p hp).2 ⟨g, Ine_le_Dec _ hg⟩ ⟨hg, h1⟩)⟩
private theorem wt_zero (D : Raw Ω c) (hD : D.Good) (r' : G ℚ Ω →* M4 (DualNumber c.O)) (hr : D.PtIn _ r')
    (hf : ∀ g i j, (r' g i j).fst = D.r0 g i j) (hw : ∀ g i j, wt i j ≠ 0 → (r' g i j).snd = 0) (g : G ℚ Ω) (i : Fin 4) :
    zOf D r' g i i = 0 := by
  obtain ⟨u1, u2, u3⟩ := zOf_unr D hD r' hr i i
  have hz : ∀ g h, (zOf D r' (g * h) i i : PadicAlgCl l) = zOf D r' g i i + zOf D r' h i i := fun g h => by
    rw [zOf_coc D r' hf, mul_comm (D.ps i g : c.O), ps_inv, one_mul, Subalgebra.coe_add]
  have hl := (tanLz D hD).2 _ (zOf_tan D hD r' hr hf 0 hw)
  refine Subtype.ext (hom_zero _ u1 hz (fun A x hx => ?_) g)
  obtain ⟨m, hm⟩ := unr_all D hD 1 _ (fun g h => by rw [hz, MonoidHom.one_apply, one_mul]) u2 u3
    ⟨0, fun s hs => by
      have h : zOf D r' s = 0 := hl ⟨s, Ine_le_Dec _ hs⟩ hs
      rw [h]
      simp⟩ A
  rw [hm x hx, MonoidHom.one_apply, one_mul, sub_self]
private theorem wt_neg (D : Raw Ω c) (hD : D.Good) (hS : SoV Ω l) (r' : G ℚ Ω →* M4 (DualNumber c.O)) (hr : D.PtIn _ r')
    (hf : ∀ g i j, (r' g i j).fst = D.r0 g i j) (hw : ∀ g i j, wt i j ≠ -wPs → (r' g i j).snd = 0) (g : G ℚ Ω) :
    zOf D r' g 2 0 = 0 := by
  obtain ⟨u1, u2, u3⟩ := zOf_unr D hD r' hr 2 0
  obtain ⟨-, -, ⟨-, -, p3⟩, -⟩ := ptIn D hD _ r' hr
  obtain ⟨-, -, -, -, -, -, -, b8, -, b10⟩ := ML.placeBasic Ω
  let f : c.O →+* PadicAlgCl l := algebraMap c.O (PadicAlgCl l)
  have hfi : Function.Injective f := Subtype.val_injective
  let θ : G ℚ Ω →* PadicAlgCl l := f.toMonoidHom.comp ((Units.coeHom c.O).comp D.Psi⁻¹)
  have hθ : ∀ g, θ g = f ((D.Psi⁻¹ g : c.Oˣ) : c.O) := fun _ => rfl
  have hP : ∀ g, ((D.Psi⁻¹ g : c.Oˣ) : c.O) = D.ps 2 g * D.ps 0 g⁻¹ := fun g => by
    rw [← Units.val_mul, show D.ps 2 = D.al from rfl, show D.ps 0 = D.al * D.Psi from rfl]
    simp
  have hz : ∀ g h, f (zOf D r' (g * h) 2 0) = f (zOf D r' g 2 0) + θ g * f (zOf D r' h 2 0) := fun g h => by
    rw [zOf_coc D r' hf, hθ, hP, map_add, map_mul]
  have hl : ∃ m, ∀ g ∈ D.Gp l, f (zOf D r' g 2 0) = θ g * m - m := by
    obtain ⟨a, m, ha, hm⟩ := (tanLz D hD).1 _ (zOf_tan D hD r' hr hf _ hw)
    have ha' : f a ≠ 0 := (map_ne_zero_iff f hfi).2 ha
    refine ⟨f m / f a, fun s hs => ?_⟩
    have h := congrFun (congrFun (hm ⟨s, hs⟩) 2) 0
    rw [Matrix.smul_apply, Matrix.smul_apply, show Xm c.O 2 0 = 1 by simp [Xm], smul_eq_mul, smul_eq_mul, mul_one] at h
    have h' := congrArg f h
    rw [map_mul, map_sub, map_mul, ← hθ] at h'
    field_simp
    linear_combination h'
  obtain ⟨m, hm⟩ := hS ((Units.map f.toMonoidHom).comp D.ψ)
    (Subgroup.isOpen_mono (fun x hx => by
      rw [MonoidHom.mem_ker] at hx ⊢
      rw [MonoidHom.comp_apply, hx, map_one]) hD.psi_open) D.e (le_trans one_le_two hD.two_le) θ
    (fun g => by
      have h : ((D.Psi⁻¹ g : c.Oˣ) : c.O) * D.ψ g * algebraMap ℤ_[l] c.O (cycZ ℚ Ω l g : ℤ_[l]) ^ D.e = 1 := by
        have h1 : (D.Psi g : c.O) = algebraMap ℤ_[l] c.O (cycZ ℚ Ω l g : ℤ_[l]) ^ D.e * D.ψ g := by
          simp [Raw.Psi, Chr.Psi, chiO]
        rw [mul_assoc, mul_comm (D.ψ g : c.O), ← h1, MonoidHom.inv_apply, Units.inv_mul]
      have h' := congrArg f h
      rw [map_mul, map_mul, map_pow, map_one] at h'
      exact h')
    (fun g => f (zOf D r' g 2 0)) u1 hz
    (unr_all D hD θ _ hz u2 u3 (hl.imp fun m hm s hs => hm s (Ine_le_Dec _ hs)))
    (fun A hA => by
      obtain ⟨t, rfl⟩ := b8 (D.pl l) A l Fact.out (hD.pl_over l Fact.out) hA
      exact cob_conj θ _ hz (D.Gp l) _ t (fun x hx => ((b10 _ t).1 x).1 hx) hl)
  have h1 : (r' D.g0 2 0).snd + D.th D.g0 * (r' D.g0⁻¹ 2 0).snd = 0 := by
    have h := congrArg TrivSqZeroExt.snd p3
    rw [Raw.hEl, Matrix.add_apply, Matrix.smul_apply, TrivSqZeroExt.snd_add, smul_eq_mul, ← Algebra.smul_def,
      TrivSqZeroExt.snd_smul, smul_eq_mul] at h
    exact h
  rw [snd_eq D, snd_eq D] at h1
  have h2 := congrArg f h1
  have e0 : f (D.ps 0 D.g0) = f (D.al D.g0) * f (D.Psi D.g0) := map_mul f _ _
  have e1 : f (D.ps 0 D.g0⁻¹) * f (D.ps 0 D.g0) = 1 := by rw [← map_mul, ps_inv, map_one]
  have e2 : θ D.g0 * f (D.Psi D.g0) = 1 := by rw [hθ, ← map_mul, MonoidHom.inv_apply, Units.inv_mul, map_one]
  have e3 : θ D.g0⁻¹ = f (D.Psi D.g0) := by rw [hθ, MonoidHom.inv_apply, map_inv, inv_inv]
  rw [map_add, map_mul, map_mul, map_mul, map_zero, hm, hm, e3, show D.th = D.ps 0 from rfl] at h2
  have n : ∀ γ : G ℚ Ω →* c.Oˣ, Raw.bar γ D.g0 ≠ 1 → f (γ D.g0) - 1 ≠ 0 := fun γ hγ h => hγ (by
    have h' : (γ D.g0 : c.O) = 1 := hfi ((sub_eq_zero.1 h).trans (map_one f).symm)
    rw [Raw.bar, h', map_one])
  have h3 : m * ((f (D.al D.g0) - 1) * (f (D.Psi D.g0) - 1)) = 0 := by
    rw [e0] at h2 e1
    linear_combination -h2 + (f (D.Psi D.g0) * m - m) * e1 + m * f (D.al D.g0) * e2
  have h4 := (mul_eq_zero.1 h3).resolve_right (mul_ne_zero (n _ hD.genElt_alpha) (n _ hD.genElt_Psi))
  apply hfi
  rw [hm, h4, map_zero, mul_zero, sub_zero]
end UpperTheory.V.GradeZeroInterpolatingElement.TangentGlobal
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.GradeZeroInterpolatingElement.TangentGlobal
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → SoV Ω l → ∀ r' : G ℚ Ω →* M4 (DualNumber c.O), D.PtIn _ r' → (∀ g i j, (r' g i j).fst = D.r0 g i j) → ∀ w, w = -wPs ∨ w = 0 → (∀ g i j, wt i j ≠ w → (r' g i j).snd = 0) → ∀ g i j, (r' g i j).snd = 0 := by
  intro Ω _ _ _ l _ c D hD hS r' hr hf w hw h g i j
  by_cases hij : wt i j = w
  swap
  · exact h g i j hij
  rw [snd_eq D]
  refine mul_eq_zero_of_left ?_ _
  rcases hw with rfl | rfl
  · have h1 := wt_neg D hD hS r' hr hf h g
    have h2 : (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) := by revert i j; decide
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · have h3 := congrFun (congrFun (zOf_sp D hD r' hf (ptIn D hD _ r' hr).1 g) 2) 0
      rw [adj_apply, Matrix.neg_apply, h1] at h3
      simpa [sgn, Fin.rev] using h3
  · obtain rfl := (wt_eq_zero i j).1 hij
    exact wt_zero D hD r' hr hf h g i
end UpperTheory.V.GradeZeroInterpolatingElement
