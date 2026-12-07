-- Prove2me | solution 1 for UpperTheory.V.Pa.Core.gensImg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:14:18.258337+00:00
-- url     : https://prove2.me/submissions/a74d0e24-3b3e-4659-ae44-60e1e3b6b84a

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_d4.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_StarMap
import Definitions.hex_bb.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_IsProLOfPL
import Definitions.hex_4c.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_PairKills
import Definitions.hex_d8.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GChmap
import Definitions.hex_cb.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_KMem
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_3f.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDetCH
import Definitions.hex_f5.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_OoMaps
import Definitions.hex_46.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpRoots
import Definitions.hex_81.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_GensImg
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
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
import Theorems.hex_d7.hex_ea.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_def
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
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_14.hex_d0.Thm_UpperTheory_V_CA_d_toDet
import Theorems.hex_06.hex_7f.Thm_UpperTheory_V_CA_d_toDet_CH
import Theorems.hex_d3.hex_ec.Thm_UpperTheory_V_CA_k_mem
import Theorems.hex_83.hex_dd.Thm_UpperTheory_V_CA_pair_kills
import Theorems.hex_22.hex_1b.Thm_UpperTheory_V_Pa_BC_phi0
import Theorems.hex_2a.hex_13.Thm_UpperTheory_V_Pa_BC_star_map
import Theorems.hex_35.hex_1e.Thm_UpperTheory_V_Pa_Core_ooMaps
import Theorems.hex_1e.hex_95.Thm_UpperTheory_V_Pa_Core_spRoots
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
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
private theorem dom_single {R G H : Type} [CommRing R] [Group G] [Group H] (φ : G →* H) (g : G) (a : R) :
    MonoidAlgebra.mapDomainRingHom R φ (MonoidAlgebra.single g a) = MonoidAlgebra.single (φ g) a := by
  simp
private theorem star_dom {l : ℕ} [Fact l.Prime] {L : Loc} {G G' : Glob l L} (h : G.Hom G') (O R : Type) [CommRing O]
    [Algebra ℤ_[l] O] [CommRing R] [Algebra O R] (n : ℕ) (y : MonoidAlgebra R G.G₀) :
    MonoidAlgebra.mapDomainRingHom R h.p₀ (G.frame.star O R n y) =
      G'.frame.star O R n (MonoidAlgebra.mapDomainRingHom R h.p₀ y) := by
  have hadd : ∀ (F : GFrame l) (a b : MonoidAlgebra R F.G₀),
      F.star O R n (a + b) = F.star O R n a + F.star O R n b := by
    intro F a b
    unfold GFrame.star
    simp
  have hsg : ∀ (F : GFrame l) (g : F.G₀) (b : R), F.star O R n (MonoidAlgebra.single g b) =
      MonoidAlgebra.single (F.conj g)⁻¹ (b * ↑((F.eps O R) g ^ (1 - (n : ℤ)))) := by
    intro F g b
    unfold GFrame.star GFrame.starOp
    simp [MonoidAlgebra.lift_single]
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    unfold GFrame.star
    simp
  | add a b ha hb => rw [hadd, map_add, ha, hb, map_add, hadd]
  | single g b => rw [hsg, dom_single, dom_single, hsg, map_inv, h.p₀_conj, h.eps_p₀]
private theorem oEl_dom {l : ℕ} [Fact l.Prime] {L : Loc} {G G' : Glob l L} (h : G.Hom G') {R : Type}
    [CommRing R] {n : ℕ} (v : L.Vl) (ψ : Fin n → L.Gv v →* Rˣ) (g : Fin n → L.Gv v) :
    MonoidAlgebra.mapDomainRingHom R h.p₀ (G.frame.oEl v ψ g) = G'.frame.oEl v ψ g := by
  unfold GFrame.oEl
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, map_sub, dom_single, map_one]
  congr 2
  exact h.p₀_φ v (g i)
private theorem charpoly_element_eq_aeval_group_element {R G : Type} [CommRing R] [Group G] {n : ℕ} (g : G) (u : Fin n → R) :
    q1El g u = Polynomial.aeval (MonoidAlgebra.single g (1 : R)) (∏ i, (Polynomial.X - Polynomial.C (u i))) := by
  unfold q1El
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, map_mul, ih (fun i => u i.succ)]
    congr 1
    simp [MonoidAlgebra.coe_algebraMap]
private theorem aeval_push {R S G : Type} [CommRing R] [CommRing S] [Group G] (f : R →+* S) (g : G)
    (P : Polynomial R) : MonoidAlgebra.mapRingHom G f (Polynomial.aeval (MonoidAlgebra.single g (1 : R)) P) =
      Polynomial.aeval (MonoidAlgebra.single g (1 : S)) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  · ext r
    simp [MonoidAlgebra.mapRingHom]
  · simp [MonoidAlgebra.mapRingHom]
private theorem le_chBar {n : ℕ} {A G : Type} [CommRing A] [Group G] [IsLocalRing A] [TopologicalSpace G]
    (D : GDet n A G) (Z : Set (MonoidAlgebra A G)) : TwoSidedIdeal.span (D.CH ∪ Z) ≤ D.chBar Z := by
  unfold GDet.chBar closureIdeal
  refine le_iInf fun N => le_iInf fun H => TwoSidedIdeal.span_mono ?_
  exact Set.subset_union_left.trans Set.subset_union_left
end

set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
namespace UpperTheory.V.Pa.Core
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (n : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (r : Resid G0.frame O n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (u : Pair r B) (J : Ideal B) (D : ℕ) (A : TWAut u J Unit D T) (W : RRObj Λ A) (m : RMaps W) [IsCO O (W.R ⧸ ii W)] (o : OoPair W) (πb : (W.R ⧸ ii W) →ₐ[O] Spo A), (∀ a, πb (Ideal.Quotient.mk (ii W) a) = m.π a) → T.ProL → Adapted T (r := r) → 1 ≤ n → ∀ z ∈ pairGens o.p ∪ qGens (O := O) (F := Λ.G.frame) Λ.ph Λ.ta (fun j i => Ideal.Quotient.mk (ii W) (W.t.U j i)) (fun j i => Ideal.Quotient.mk (ii W) (W.t.y j i)), MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀ (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom z) ∈ TwoSidedIdeal.span (MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A)) '' augmentationIdealKernel u) := by
  intro l _ L G0 T Λ n O _ _ _ _ _ r B _ _ _ u J D A W m _ o πb hπb hPL hAd hn z hz
  haveI := IsCoef.complete (l := l) (O := O)
  haveI := IsCoef.finite (l := l) (O := O)
  haveI := IsCoef.char (l := l) (O := O)
  obtain ⟨-, -, hstarCH, -, -⟩ := UpperTheory.V.CA.pair_kills r u (BC.phi0 l L G0 T hPL) hn
  have hmaps := ooMaps l L G0 T Λ n O r B u J D A W m o πb hπb
  obtain ⟨-, -, -, hU, hy⟩ := m.π_maps
  have hsm1 := BC.star_map l Λ.G.frame O O (W.R ⧸ ii W) (Spo A) πb.toRingHom
    (fun a => πb.commutes _)
  have hsm2 := BC.star_map l G0.frame O O B (Spo A) (algebraMap B (Spo A))
    (fun a => (IsScalarTower.algebraMap_apply O B (Spo A) _).symm)
  have hΦstar : ∀ x : MonoidAlgebra (W.R ⧸ ii W) Λ.G.G₀,
      MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
        (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom (Λ.G.frame.star O (W.R ⧸ ii W) n x)) =
      G0.frame.star O (Spo A) n (MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
        (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom x)) := by
    intro x
    rw [hsm1.2.1, star_dom]
  have halg : ∀ x : MonoidAlgebra B G0.G₀,
      MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A)) (G0.frame.star O B n x) =
      G0.frame.star O (Spo A) n (MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A)) x) :=
    hsm2.2.1 n
  have hmem : ∀ c ∈ augmentationIdealKernel u, MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A)) c ∈
      TwoSidedIdeal.span (MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A)) '' augmentationIdealKernel u) :=
    fun c hc => TwoSidedIdeal.subset_span ⟨c, hc, rfl⟩
  have hCH : ∀ c ∈ TwoSidedIdeal.span u.D.CH, c ∈ augmentationIdealKernel u :=
    fun c hc => le_chBar u.D (pairGens u) (TwoSidedIdeal.span_mono Set.subset_union_left hc)
  have hPG : ∀ c ∈ pairGens u, c ∈ augmentationIdealKernel u :=
    fun c hc => le_chBar u.D (pairGens u) (TwoSidedIdeal.subset_span (Set.subset_union_right hc))
  have hCHq : ∀ j, Polynomial.aeval (MonoidAlgebra.single (T.sg j) (1 : B))
      (u.D.chi (MonoidAlgebra.single (T.sg j) 1)) ∈ TwoSidedIdeal.span u.D.CH := by
    intro j
    rw [← UpperTheory.V.CA.d_toDet_CH, ← (UpperTheory.V.CA.d_toDet u.D _).1]
    exact UpperTheory.V.CA.k_mem _ _
  have hq1 : ∀ j, MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
      (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom
        (q1El (Λ.ph j) (fun i => Ideal.Quotient.mk (ii W) (W.t.U j i)))) =
      MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A))
        (Polynomial.aeval (MonoidAlgebra.single (T.sg j) (1 : B))
          (u.D.chi (MonoidAlgebra.single (T.sg j) 1))) := by
    intro j
    have e1 : MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
        (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom
          (q1El (Λ.ph j) (fun i => Ideal.Quotient.mk (ii W) (W.t.U j i)))) =
        q1El (T.sg j) (fun i => Sp.u (fun j ↦ u.D.chi (MonoidAlgebra.single (T.sg j) 1))
          (fun j i ↦ (algebraMap O B) (A.ut j i)) j i) := by
      unfold q1El
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      congr 2
      funext i
      clear hz hmaps hstarCH hsm1 hsm2 hΦstar halg hmem hCH hPG hCHq hy
      have hU' : m.π (W.t.U j i) = Sp.u (fun j ↦ u.D.chi (MonoidAlgebra.single (T.sg j) 1))
          (fun j i ↦ (algebraMap O B) (A.ut j i)) j i := hU j i
      have hms : ∀ (g : Λ.G.G₀) (a : W.R ⧸ ii W), MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom
          (MonoidAlgebra.single g a) = MonoidAlgebra.single g (πb a) := fun g a => by
        simp [MonoidAlgebra.mapRingHom]
      simp only [Function.comp_apply, map_sub, hms, dom_single, map_one, hπb, hU', Λ.p_ph]
    rw [e1, charpoly_element_eq_aeval_group_element, (spRoots B T.q n _ _ j).1, ← aeval_push]
  have hq2 : ∀ j i, MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
      (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom
        (q2El (Λ.ph j) (Λ.ta j) (fun i => Ideal.Quotient.mk (ii W) (W.t.U j i)) i
          (Ideal.Quotient.mk (ii W) (W.t.y j i)))) = 0 := by
    intro j i
    unfold q2El
    rw [map_mul, map_mul]
    apply mul_eq_zero_of_right
    clear hz hmaps hstarCH hsm1 hsm2 hΦstar halg hmem hCH hPG hCHq hU hq1
    have hy' : m.π (W.t.y j i) = 0 := hy j i
    have hms : ∀ (g : Λ.G.G₀) (a : W.R ⧸ ii W), MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom
        (MonoidAlgebra.single g a) = MonoidAlgebra.single g (πb a) := fun g a => by
      simp [MonoidAlgebra.mapRingHom]
    simp only [map_sub, hms, dom_single, map_one, hπb, hy', Λ.p_ta]
    simp
    rw [sub_eq_zero]
    exact MonoidAlgebra.one_def.symm
  have hstar0 : G0.frame.star O (Spo A) n 0 = 0 := by
    unfold GFrame.star
    simp
  unfold pairGens qGens at hz
  simp only [Set.mem_union, Set.mem_setOf_eq] at hz
  rcases hz with ((⟨v, g, rfl | rfl⟩ | ⟨w, g, hg, rfl | rfl⟩) | (⟨j, rfl | rfl⟩ | ⟨j, i, rfl | rfl⟩))
  · have eo : MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
        (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom (Λ.G.frame.oEl v (o.p.ψ v) g)) =
        MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A)) (G0.frame.oEl v (u.ψ v) g) := by
      rw [hsm1.2.2, oEl_dom, hsm2.2.2]
      congr 1
      funext i
      exact hmaps.2 v i
    rw [eo]
    exact hmem _ (hPG _ (by unfold pairGens; exact Or.inl ⟨v, g, Or.inl rfl⟩))
  · have eo : MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
        (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom (Λ.G.frame.oEl v (o.p.ψ v) g)) =
        MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A)) (G0.frame.oEl v (u.ψ v) g) := by
      rw [hsm1.2.2, oEl_dom, hsm2.2.2]
      congr 1
      funext i
      exact hmaps.2 v i
    rw [hΦstar, eo, ← halg]
    exact hmem _ (hPG _ (by unfold pairGens; exact Or.inl ⟨v, g, Or.inr rfl⟩))
  · have hg' : Λ.h.p₀ g ∈ r.Ip w := by
      unfold Resid.Ip at hg ⊢
      rw [Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
      obtain ⟨hIu, hch⟩ := hg
      refine ⟨?_, fun i => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hIu
        exact ⟨x, hx, (Λ.h.p₀_φu w x).symm⟩
      · have hc := hch i
        rw [MonoidHom.mem_ker, o.compat.1 i, MonoidHom.comp_apply] at hc
        exact hc
    have hms : ∀ (g : Λ.G.G₀) (a : W.R ⧸ ii W), MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom
        (MonoidAlgebra.single g a) = MonoidAlgebra.single g (πb a) := fun g a => by
      simp [MonoidAlgebra.mapRingHom]
    have hma : ∀ (g : G0.G₀) (a : B), MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A))
        (MonoidAlgebra.single g a) = MonoidAlgebra.single g (algebraMap B (Spo A) a) := fun g a => by
      simp [MonoidAlgebra.mapRingHom]
    have e : MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
        (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom (MonoidAlgebra.single g 1 - 1)) =
        MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A)) (MonoidAlgebra.single (Λ.h.p₀ g) 1 - 1) := by
      rw [map_sub, map_sub, map_one, map_one, hms, dom_single, map_sub, map_one, hma, map_one, map_one]
    rw [e]
    exact hmem _ (hPG _ (by unfold pairGens; exact Or.inr ⟨w, Λ.h.p₀ g, hg', Or.inl rfl⟩))
  · have hg' : Λ.h.p₀ g ∈ r.Ip w := by
      unfold Resid.Ip at hg ⊢
      rw [Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
      obtain ⟨hIu, hch⟩ := hg
      refine ⟨?_, fun i => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hIu
        exact ⟨x, hx, (Λ.h.p₀_φu w x).symm⟩
      · have hc := hch i
        rw [MonoidHom.mem_ker, o.compat.1 i, MonoidHom.comp_apply] at hc
        exact hc
    have hms : ∀ (g : Λ.G.G₀) (a : W.R ⧸ ii W), MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom
        (MonoidAlgebra.single g a) = MonoidAlgebra.single g (πb a) := fun g a => by
      simp [MonoidAlgebra.mapRingHom]
    have hma : ∀ (g : G0.G₀) (a : B), MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A))
        (MonoidAlgebra.single g a) = MonoidAlgebra.single g (algebraMap B (Spo A) a) := fun g a => by
      simp [MonoidAlgebra.mapRingHom]
    have e : MonoidAlgebra.mapDomainRingHom (Spo A) Λ.h.p₀
        (MonoidAlgebra.mapRingHom Λ.G.G₀ πb.toRingHom
          (Λ.G.frame.star O (W.R ⧸ ii W) n (MonoidAlgebra.single g 1) - 1)) =
        MonoidAlgebra.mapRingHom G0.G₀ (algebraMap B (Spo A))
          (G0.frame.star O B n (MonoidAlgebra.single (Λ.h.p₀ g) 1) - 1) := by
      rw [map_sub, map_sub, map_one, map_one, hΦstar, hms, dom_single, map_sub, map_one, halg, hma,
        map_one, map_one]
    rw [e]
    exact hmem _ (hPG _ (by unfold pairGens; exact Or.inr ⟨w, Λ.h.p₀ g, hg', Or.inr rfl⟩))
  · rw [hq1]
    exact hmem _ (hCH _ (hCHq j))
  · rw [hΦstar, hq1, ← halg]
    exact hmem _ (hCH _ (hstarCH _ (hCHq j)))
  · rw [hq2]
    exact TwoSidedIdeal.zero_mem _
  · rw [hΦstar, hq2, hstar0]
    exact TwoSidedIdeal.zero_mem _
end UpperTheory.V.Pa.Core
