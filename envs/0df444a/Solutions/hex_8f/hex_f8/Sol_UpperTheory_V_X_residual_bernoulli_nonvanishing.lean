-- Prove2me | solution 1 for UpperTheory.V.X.residual_bernoulli_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:29:50.912886+00:00
-- url     : https://prove2.me/submissions/24897f64-2a17-4a5e-bdec-9b1cd67d19dd

import Definitions.hex_eb.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_UnramifiedCocycleIsCoboundaryOfBernoulliUnit
import Definitions.hex_f0.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Counts
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_aa.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_HomKill
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_23.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BOneSum
import Definitions.hex_ea.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_ResidualBernoulliNonvanishing
import Theorems.hex_cd.hex_9c.Thm_Formalism_FrobeniusOrbits_Cond_two_dvd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
import Theorems.hex_1a.hex_40.Thm_UpperTheory_V_Base_normO
import Theorems.hex_f4.hex_e6.Thm_UpperTheory_V_Bern_b_one
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_f2.hex_6a.Thm_UpperTheory_V_Chr_cls_spec
import Theorems.hex_a4.hex_2b.Thm_UpperTheory_V_ML_galBasic
import Theorems.hex_6d.hex_5b.Thm_UpperTheory_V_Odd_homKill
import Theorems.hex_4e.hex_8b.Thm_UpperTheory_V_Stick_red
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.ML UpperTheory.V.X
private theorem unit_of_norm {l : ℕ} [Fact l.Prime] (c : HV.Coef l) (x : c.O) (hx : ‖(x : PadicAlgCl l)‖ = 1) : IsUnit x := by
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h := normO l c.O x h0
  rw [hx, one_pow] at h
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h1 : (IsDiscreteValuationRing.addVal c.O x).toNat = 0 := by
    by_contra hne
    exact absurd h.symm (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hl) hne).ne
  rcases ENat.toNat_eq_zero.1 h1 with h2 | h2
  · exact IsDiscreteValuationRing.addVal_eq_zero_iff.1 h2
  · exact absurd (IsDiscreteValuationRing.addVal_eq_top_iff.1 h2) h0
private theorem unit_of_red {l : ℕ} [Fact l.Prime] (c : HV.Coef l) {k : Type} [Field k] [CharP k l] (red : c.O →+* k)
    (x : c.O) (hx : red x ≠ 0) : IsUnit x := by
  have hl0 : (l : c.O) ≠ 0 := by
    intro h
    have h' : ((l : c.O) : PadicAlgCl l) = 0 := by rw [h]; rfl
    have : (l : PadicAlgCl l) = 0 := by simpa using h'
    exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) this
  have hk : RingHom.ker red ≠ ⊥ := fun h => hl0 (by
    have : (l : c.O) ∈ RingHom.ker red := by rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
    rwa [h, Ideal.mem_bot] at this)
  have hm := IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime red).isMaximal hk)
  by_contra hu
  exact hx (RingHom.mem_ker.1 (hm ▸ (IsLocalRing.mem_maximalIdeal x).2 hu))
private theorem red_chi (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {O k : Type} [CommRing O]
    [Algebra ℤ_[l] O] [Field k] [CharP k l] (red : O →+* k) {N : ℕ} [NeZero N] (hN : l ∣ N) (g : G ℚ Ω) (a : ℕ)
    (ha : (a : ZMod N) = Chr.cls ℚ Ω N g) : red (chiO ℚ Ω l O g : O) = a := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  haveI hE : ∀ i, HasEnoughRootsOfUnity Ω (l ^ i) := fun i => inferInstance
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω l
  set x : ℤ_[l] := (cyclotomicCharacter Ω l g.toRingEquiv).val with hx
  have hζN : ζ ^ N = 1 := by
    obtain ⟨d, rfl⟩ := hN
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have h1 : g ζ = ζ ^ (x.toZModPow 1).val :=
    cyclotomicCharacter.spec l g.toRingEquiv ζ (by rw [pow_one, hζ.pow_eq_one])
  have h2 : g ζ = ζ ^ a := by
    rw [Chr.cls_spec N g ζ hζN, ← ha, ZMod.val_natCast, ← pow_eq_pow_mod a hζN]
  have h3 : (x.toZModPow 1).val ≡ a [MOD l] := by
    have := h1.symm.trans h2
    rw [pow_eq_pow_mod _ hζ.pow_eq_one, pow_eq_pow_mod a hζ.pow_eq_one] at this
    exact hζ.pow_inj (Nat.mod_lt _ (NeZero.pos l)) (Nat.mod_lt _ (NeZero.pos l)) this
  have h4 : x - ((x.toZModPow 1).val : ℕ) ∈ RingHom.ker (PadicInt.toZModPow (p := l) 1) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h4
  obtain ⟨y, hy⟩ := h4
  have h5 : x = y * l ^ 1 + ((x.toZModPow 1).val : ℕ) := by rw [hy]; ring
  show red (algebraMap ℤ_[l] O x) = a
  rw [← (CharP.natCast_eq_natCast k l).2 h3]
  conv_lhs => rw [h5]
  simp only [map_add, map_mul, map_natCast, pow_one, CharP.cast_eq_zero, mul_zero, zero_add]
private theorem red_ne_one {O k : Type} [CommRing O] [IsDomain O] [Field k] (l : ℕ) [CharP k l] (red : O →+* k) (x : O) (n : ℕ)
    (hn : ¬ l ∣ n) (hx : x ^ n = 1) (h1 : x ≠ 1) : red x ≠ 1 := by
  intro h
  have hs : ∑ i ∈ Finset.range n, x ^ i = 0 := by
    have := mul_geom_sum x n
    rw [hx, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  have := congrArg red hs
  simp only [map_sum, map_pow, h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at this
  exact hn ((CharP.cast_eq_zero_iff k l n).1 this)
private theorem sum_units {R : Type} [CommRing R] {N : ℕ} [NeZero N] (ψ : DirichletCharacter R N) (f : ZMod N → R) :
    ∑ b : (ZMod N)ˣ, f b * ψ b = ∑ b : ZMod N, f b * ψ b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (ZMod N)ˣ).map ⟨Units.val, Units.val_injective⟩)),
    Finset.sum_map]
  · rfl
  · intro x _ hx
    rw [ψ.map_nonunit, mul_zero]
    rintro ⟨u, rfl⟩
    exact hx (Finset.mem_map.2 ⟨u, Finset.mem_univ _, rfl⟩)
private theorem sum_icc {R : Type} [CommRing R] {N : ℕ} [NeZero N] (Φ : ZMod N → R) (h0 : Φ 0 = 0) :
    ∑ a ∈ Finset.Icc 1 N, Φ (a : ZMod N) * (a : R) = ∑ b : ZMod N, (b.val : R) * Φ b := by
  have h1 : ∑ a ∈ Finset.range N, Φ (a : ZMod N) * (a : R) = ∑ b : ZMod N, (b.val : R) * Φ b := by
    refine Finset.sum_bij (fun a _ => (a : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb h
      exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 h) (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
    · intro b _
      exact ⟨b.val, Finset.mem_range.2 (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
    · intro a ha
      rw [ZMod.val_cast_of_lt (Finset.mem_range.1 ha), mul_comm]
  have h2 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h3 := Finset.sum_range_succ (fun a : ℕ => Φ (a : ZMod N) * (a : R)) N
  rw [h2, Finset.sum_insert (by simp), h1] at h3
  simpa [h0] using h3
private theorem sum_eone {R : Type} [Field R] [CharZero R] {N : ℕ} [NeZero N] (ψ : DirichletCharacter R N) (hψ : ψ ≠ 1)
    (a : ℕ) (ha : a.Coprime N) :
    ∑ b : (ZMod N)ˣ, (B4.Eone N a b : R) * ψ b = (1 - a * ψ a) * Bern.genB 1 (ψ : ZMod N → R) := by
  have hs := MulChar.sum_eq_zero_of_ne_one hψ
  have hN : (N : R) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h0 : ψ 0 = 0 := by
    refine ψ.map_nonunit fun h => hψ ?_
    have : Subsingleton (ZMod N) := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 h)
    exact MulChar.ext fun u => by rw [Subsingleton.elim u 1]; simp
  have hB := Bern.b_one ψ hs
  rw [sum_icc _ h0] at hB
  have hj : ∀ b : ZMod N, (N : R) * (B4.jv N a b : R) = a * ((B4.yCl a b).val : R) - b.val := fun b => by
    have hdvd : (N : ℤ) ∣ (a : ℤ) * ((B4.yCl a b).val : ℤ) - (b.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, B4.yCl, ← mul_assoc, ZMod.coe_mul_inv_eq_one a ha, one_mul, sub_self]
    have := Int.mul_ediv_cancel' hdvd
    rw [B4.jv]
    exact_mod_cast congrArg (Int.cast : ℤ → R) this
  have hy : ∑ b : ZMod N, ((B4.yCl a b).val : R) * ψ b = ψ a * ∑ b : ZMod N, (b.val : R) * ψ b := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (ZMod.unitOfCoprime a ha).mulLeft]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : B4.yCl a ((a : ZMod N) * b) = b := by
      rw [B4.yCl, ← mul_assoc, mul_comm _ (a : ZMod N), ZMod.coe_mul_inv_eq_one a ha, one_mul]
    simp only [Units.mulLeft_apply, ZMod.coe_unitOfCoprime, this, map_mul]
    ring
  rw [sum_units ψ fun b => (B4.Eone N a b : R)]
  apply mul_left_cancel₀ hN
  have e : ∀ b : ZMod N, (N : R) * ((B4.Eone N a b : R) * ψ b) =
      (N * ((((a : ℤ) - 1) / 2 : ℤ) : R)) * ψ b - (a * (((B4.yCl a b).val : R) * ψ b) - b.val * ψ b) := fun b => by
    rw [B4.Eone, Int.cast_sub]
    linear_combination (-ψ b) * hj b
  rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hs, hy]
  linear_combination (a * ψ a - 1) * hB
private theorem zero_of_unr {Γ k : Type} [Group Γ] [Field k] (l : ℕ) [CharP k l] (K H : Subgroup Γ) (hH : ¬ l ∣ H.relIndex K)
    (z : Γ → k) (hz : ∀ g ∈ K, ∀ h, z (g * h) = z g + z h) (h0 : ∀ g ∈ H, g ∈ K → z g = 0) : ∀ g ∈ K, z g = 0 := by
  intro g hg
  let φ : K →* Multiplicative k := MonoidHom.mk' (fun u => Multiplicative.ofAdd (z u)) fun a b => by
    rw [Subgroup.coe_mul, hz _ a.2, ofAdd_add]
  have hle : H.subgroupOf K ≤ φ.ker := fun u hu => congrArg Multiplicative.ofAdd (h0 u hu u.2)
  have h1 : φ ⟨g, hg⟩ ^ φ.ker.index = 1 := by
    rw [← map_pow]
    exact φ.ker.pow_index_mem _
  have h2 : (φ.ker.index : k) * z g = 0 := by
    rw [← nsmul_eq_mul]
    exact congrArg Multiplicative.toAdd h1
  refine (mul_eq_zero.1 h2).resolve_left fun h => hH ?_
  exact ((CharP.cast_eq_zero_iff k l _).1 h).trans (Subgroup.index_dvd_of_le hle)
private theorem exists_odd {N : ℕ} [NeZero N] (hN : 2 < N) (b : (ZMod N)ˣ) :
    ∃ a : ℕ, Odd a ∧ a.Coprime N ∧ (a : ZMod N) = b := by
  have hc := ZMod.val_coe_unit_coprime b
  rcases Nat.even_or_odd (b : ZMod N).val with h | h
  · refine ⟨(b : ZMod N).val + N, h.add_odd ?_, by simpa using hc, by simp⟩
    rw [← Nat.not_even_iff_odd]
    intro h'
    have := Nat.dvd_gcd h.two_dvd h'.two_dvd
    rw [hc] at this
    omega
  · exact ⟨_, h, hc, ZMod.natCast_zmod_val _⟩
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.ML UpperTheory.V.X
namespace UpperTheory.V.X
theorem _root_.solution :
    UnramifiedCocycleIsCoboundaryOfBernoulliUnit := by
  intro Ω _ _ _ l _ hl c k _ _ red N _ χ hχ hord hcyc hB z hz hunr
  set γ := redChar Ω red χ with hγ
  have hγv : ∀ g, (γ g : k) = red (χ (Chr.cls ℚ Ω N g)) := fun g => by
    rw [← MulChar.coe_toUnitHom]; rfl
  obtain ⟨hnorm, -, hcomm, hlift, -⟩ := galBasic Ω N (NeZero.ne N)
  choose σ hσ using hlift
  have hcls : ∀ b, Chr.cls ℚ Ω N (σ b) = b := fun b => (Chr.clsFacts ℚ Ω N).2.2.1 _ b (hσ b)
  have hfix : ∀ u ∈ fixMu ℚ Ω N, γ u = 1 := fun u hu => by
    have : Chr.cls ℚ Ω N u = 1 := (Chr.clsFacts ℚ Ω N).2.2.1 u 1 fun x hx => by
      rw [Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hx, pow_one]
      exact hu x hx
    ext
    rw [hγv, this, Units.val_one, map_one, map_one, Units.val_one]
  obtain ⟨b₀, hb₀⟩ : ∃ b : (ZMod N)ˣ, χ b ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (MulChar.ext fun u => by rw [h u, MulChar.one_apply_coe])
  have hN : 2 < N := by
    by_contra h
    have h1 : N = 1 ∨ N = 2 := by have := NeZero.pos N; omega
    have : b₀ = 1 := by rcases h1 with rfl | rfl <;> exact Subsingleton.elim _ _
    exact hb₀ (by rw [this, Units.val_one, map_one])
  have hγ₀ : (γ (σ b₀) : k) ≠ 1 := by
    rw [hγv, hcls]
    refine red_ne_one l red _ (orderOf χ) hord ?_ hb₀
    rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  obtain ⟨a, hao, hac, har⟩ : ∃ a : ℕ, Odd a ∧ a.Coprime N ∧ red (χ a) ≠ a := by
    by_cases hlN : l ∣ N
    · obtain ⟨g, hg⟩ := hcyc
      obtain ⟨a, h1, h2, h3⟩ := exists_odd hN (Chr.cls ℚ Ω N g)
      refine ⟨a, h1, h2, ?_⟩
      rwa [hγv, red_chi Ω red hlN g a h3, ← h3] at hg
    · have hc := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hlN
      refine ⟨l, (Fact.out : l.Prime).odd_of_ne_two hl, hc, ?_⟩
      rw [CharP.cast_eq_zero k l]
      exact ((((ZMod.isUnit_iff_coprime l N).2 hc).map χ).map red).ne_zero
  have hinv : ∀ b : (ZMod N)ˣ, χ b * χ⁻¹ b = 1 := fun b => by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
  have hS : red (∑ b : (ZMod N)ˣ, (B4.Eone N a b : c.O) * χ⁻¹ b) ≠ 0 := by
    have hu : IsUnit (1 - a * χ⁻¹ a : c.O) := by
      refine unit_of_red c red _ fun h => har ?_
      have h1 := congrArg red (hinv (ZMod.unitOfCoprime a hac))
      rw [ZMod.coe_unitOfCoprime, map_mul, map_one] at h1
      rw [map_sub, map_mul, map_one, map_natCast] at h
      linear_combination red (χ a) * h + (a : k) * h1
    obtain ⟨u, hu⟩ := hu
    have hψ : χ⁻¹.ringHomComp c.O.val.toRingHom ≠ 1 :=
      (MulChar.ringHomComp_ne_one_iff Subtype.val_injective).2 (inv_ne_one.2 hχ)
    have h1 := sum_eone _ hψ a hac
    have h2 : c.O.val ((u⁻¹ : c.Oˣ) * ∑ b : (ZMod N)ˣ, (B4.Eone N a b : c.O) * χ⁻¹ b) =
        Bern.genB 1 (χ⁻¹.ringHomComp c.O.val.toRingHom : ZMod N → PadicAlgCl l) := by
      have e1 : c.O.val (∑ b : (ZMod N)ˣ, (B4.Eone N a b : c.O) * χ⁻¹ b) =
          c.O.val u * Bern.genB 1 (χ⁻¹.ringHomComp c.O.val.toRingHom : ZMod N → PadicAlgCl l) := by
        rw [hu, map_sub, map_one, map_mul, map_natCast, map_sum]
        refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h1
        rw [map_mul, map_intCast]
        rfl
      rw [map_mul, e1, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    exact ((isUnit_of_mul_isUnit_right (unit_of_norm c _ ((congrArg norm h2).trans hB))).map red).ne_zero
  have hz1 : ∀ g, γ g = 1 → ∀ h, z (g * h) = z g + z h := fun g hg h => by
    rw [hz.2, hg, Units.val_one, one_smul]
  have hφ : (fun u : fixMu ℚ Ω N => z u) ∈ Kum.XDual 1 (fixMu ℚ Ω N) k k := by
    refine ⟨hz.1.comp_continuous continuous_subtype_val, fun u v => hz1 _ (hfix _ u.2) _, fun A u hu => ?_,
      fun A hA => absurd hA (by simp)⟩
    obtain ⟨H, hH, h0⟩ := hunr A
    exact zero_of_unr l _ H hH z (fun g hg => hz1 g hg.2) (fun g hg hg' => h0 g hg hg'.1 hg'.2) u ⟨hu, hfix _ u.2⟩
  have hz0 : ∀ u ∈ fixMu ℚ Ω N, z u = 0 := fun u hu => by
    have hw : ∀ b, (σ b)⁻¹ * u * σ b ∈ fixMu ℚ Ω N := fun b => hnorm.conj_mem' u hu (σ b)
    have h := homKill ℚ Ω N 1 (fun _ τ _ x => by simp) hN a hao hac k k 1 _ hφ (fun b => (σ b).toRingEquiv) hσ ⟨u, hu⟩
      (fun b => ⟨_, hw b⟩) fun b y => ((σ b).apply_symm_apply _).symm
    have hv : ∀ b, z ((σ b)⁻¹ * u * σ b) = red (χ⁻¹ b) * z u := fun b => by
      have h1 := hz.2 (σ b) ((σ b)⁻¹ * u * σ b)
      rw [mul_assoc, mul_inv_cancel_left, hz1 u (hfix u hu), hγv, hcls, smul_eq_mul] at h1
      have h2 := congrArg red (hinv b)
      rw [map_mul, map_one] at h2
      rw [mul_assoc]
      linear_combination (-red (χ⁻¹ b)) * h1 - z ((σ b)⁻¹ * (u * σ b)) * h2
    refine (mul_eq_zero.1 (Eq.trans ?_ h)).resolve_left hS
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_intCast, zsmul_eq_mul, mul_assoc, ← hv]
  refine ⟨z (σ b₀) / ((γ (σ b₀) : k) - 1), fun g => ?_⟩
  have h1 := hz1 _ (hfix _ (hcomm g (σ b₀))) (σ b₀ * g)
  rw [hz0 _ (hcomm g (σ b₀)), zero_add, show g * σ b₀ * g⁻¹ * (σ b₀)⁻¹ * (σ b₀ * g) = g * σ b₀ by group, hz.2, hz.2,
    smul_eq_mul, smul_eq_mul] at h1
  have h2 := sub_ne_zero.2 hγ₀
  field_simp
  linear_combination -h1
end UpperTheory.V.X
