-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BallMean.weighted_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:14:23.714827+00:00
-- url     : https://prove2.me/submissions/1bd4d8d0-69a3-436f-9fb9-3afb5027990d

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_aa.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGroupDictionaryStatement
import Definitions.hex_7f.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FundamentalSetToFundamentalDomainStatement
import Definitions.hex_ef.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumIntegralBoundStatement
import Definitions.hex_ae.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumContinuousCuspWeightMeasurableStatement
import Definitions.hex_12.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmFieldSmallIntegralBasisStatement
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_54.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSet
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_CuspTieOn_restrict
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_d6.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallHess_ballB_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_79.hex_6f.Thm_GroundTheory_Automorphic_conjCME_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_fe.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdaptedReduction_full_6ef686492b3f
import Theorems.hex_77.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicCovolumeFinite_full_a3241745ead3
import Theorems.hex_26.hex_11.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_full_3f9d16ba07a2
import Theorems.hex_28.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchCovolumeBound_full_32df33147c52
import Theorems.hex_29.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchInvariant_full_27d84e563b7b
import Theorems.hex_b0.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchLatticeDiscrete_full_bd0747c1a572
import Theorems.hex_4d.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_full_4387e2f9e1ad
import Theorems.hex_a0.hex_18.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArithmeticCovolumeFinite_full_6e1344b1976a
import Theorems.hex_ee.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedIndexSubgroupsFinite_full_e10f9c3d2efe
import Theorems.hex_a7.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedInverseCompact_full_c074557e8935
import Theorems.hex_5b.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CoeffLatticeBasis_full_37560016a574
import Theorems.hex_2b.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementExtension_full_dc1330b2e238
import Theorems.hex_eb.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementForm_full_04831e67ed3f
import Theorems.hex_3c.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementLattice_full_a5de2f576c85
import Theorems.hex_cc.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CongruenceUnitsFiniteIndex_full_48aa008085c7
import Theorems.hex_dd.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DiscreteFundamentalDomain_full_17870e24ed42
import Theorems.hex_5f.hex_79.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenReflectionMaps_full_eb024be5b477
import Theorems.hex_ad.hex_45.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenReflection_full_9d4c6e78c06b
import Theorems.hex_3d.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenspacesOrthogonal_full_7b39e6474ee3
import Theorems.hex_ee.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramAtData_full_b183a98ece16
import Theorems.hex_5e.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramDetermines_full_a4b470b572c5
import Theorems.hex_60.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermAtPlace_full_68be993a1eb9
import Theorems.hex_1d.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HyperbolicPairTransitive_full_7758d23aeadc
import Theorems.hex_1c.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IdealClassesFinite_full_593645240fa2
import Theorems.hex_cf.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IndexLeDet_full_03c604538912
import Theorems.hex_63.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegerSmallAtPlaces_full_bca8be0d3dc1
import Theorems.hex_fd.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFamilyBound_full_6aeeec36b67e
import Theorems.hex_e0.hex_05.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IsotropicScaling_full_76051f94ca34
import Theorems.hex_d9.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IsotropicSplit_full_73a38aeb2598
import Theorems.hex_2d.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_KTransitive_full_de33e6e3bdaf
import Theorems.hex_4e.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticeOrbitsFiniteBelow_full_5eab0ce9f2ed
import Theorems.hex_b7.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticeOrbitsFinite_full_f5d75ed0872e
import Theorems.hex_a5.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticePointsBelowFinite_full_31717c358f61
import Theorems.hex_73.hex_38.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenCauchySchwarz_full_d9ccc21c8c48
import Theorems.hex_b7.hex_88.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenSq_full_b6632b23f908
import Theorems.hex_39.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineCoeffsFG_full_f75024dde89b
import Theorems.hex_ef.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineIndexCoeffs_full_11b9570e9e38
import Theorems.hex_c0.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineIndexNeZero_full_a2954ee6234f
import Theorems.hex_16.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineNormalForm_full_5499495ebd8a
import Theorems.hex_58.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LinePairOrbitsFinite_full_1ea6830dae70
import Theorems.hex_d0.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MahlerCompactness_full_3ba298804192
import Theorems.hex_a3.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantBound_full_c77741432512
import Theorems.hex_89.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantExists_full_d103051e9f22
import Theorems.hex_32.hex_90.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantTransport_full_b3e05d225a9e
import Theorems.hex_fc.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MinkowskiVolumeForm_full_514946a20e97
import Theorems.hex_e1.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ParabolicDecomposition_full_6e81167af0dd
import Theorems.hex_50.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_PhaseOnMinus_full_44c686e42e3b
import Theorems.hex_00.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ReducedBasisBound_full_b1a6fb7e49c5
import Theorems.hex_fa.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ScalingLaw_full_a63a0e46e62c
import Theorems.hex_04.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ShortVectorIsotropic_full_9219ccf91782
import Theorems.hex_47.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ShortestVectorIndex_full_7ad39a073ea9
import Theorems.hex_d7.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusEmbedding_full_0917b46e4771
import Theorems.hex_02.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusIntegralHomogeneous_full_c18491f097fd
import Theorems.hex_b4.hex_01.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusModulus_full_df2cc483eef2
import Theorems.hex_87.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldOrbit_full_b0f2b5bf75fd
import Theorems.hex_31.hex_27.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingIntegral_full_4641fa6e27e6
import Theorems.hex_3c.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentCentral_full_447954d64b14
import Theorems.hex_fb.hex_71.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnipotentHorizontal_full_bd87c803c57b
import Theorems.hex_e3.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VecAtNeZero_full_54bd14e8d80c
import Theorems.hex_2b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VolumeFormIntComb_full_af41ef05ec04
import Theorems.hex_26.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightPos_full_746c6b2c36d4
import Theorems.hex_4b.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedIndexBound_full_125e1b6d4ef4
import Theorems.hex_6f.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedLenSmul_full_c28013818b92
import Theorems.hex_ab.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedNormSq_full_2ecfe361a9c4
import Theorems.hex_c4.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedSpaceDim_full_1ce2fcd72dee
import Theorems.hex_85.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WittPartner_full_42037d6943f7
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_be.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_AvoidMatrixLemma_full_699985b34518
import Theorems.hex_4c.hex_16.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_CuspWeightBound_full_bc3315d391dc
import Theorems.hex_fe.hex_61.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_InteriorDichotomy_full_5d45c38e8778
import Theorems.hex_43.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_LimitInEpsilon_full_5ae3fdea0343
import Theorems.hex_46.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanCountBound_full_cf6977987455
import Theorems.hex_7c.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanCuspWeight_full_2b89471f33ad
import Theorems.hex_34.hex_10.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MeanLogPlus_full_5c0d85015300
import Theorems.hex_9d.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MinkowskiCovolumeBound_full_9862e88ed44a
import Theorems.hex_88.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_PackingCount_full_d74f50faee17
import Theorems.hex_07.hex_28.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ReductionSmallFirst_full_238fd02297f5
import Theorems.hex_40.hex_36.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ReductionSmallLast_full_4a8b12787c1b
import Theorems.hex_09.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_ShortVectorsOrthogonal_full_d0fd9770f772
import Theorems.hex_f5.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_TailBound_full_e0bfe1baca07
import Theorems.hex_e2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_TelescopeMetric_full_6a6e9cf5765a
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.ballB_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.conjCME_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.hermTraceBilin_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
open GroundTheory.Heights₂.Heights.LowerBound
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
theorem _root_.solution {X : Type} [MeasurableSpace X] (m : Measure X) (S : Set X) (d U lam : X → ℝ) (f j' : ℕ) (vr rd : ℝ)
    (hd : Measurable d) (hdpos : ∀ x, 0 < d x)
    (h0 : ∫⁻ t in S, ENNReal.ofReal (d t) ∂m ≠ 0) (hT : ∫⁻ t in S, ENNReal.ofReal (d t) ∂m ≠ ⊤)
    (U_meas : Measurable U) (lam_meas : Measurable lam) (lam_pos : ∀ z, 0 < lam z) (U_nonneg : ∀ z, 0 ≤ U z)
    (U_le : ∀ z, U z ≤ f * j' * (2 * max 0 (Real.log (1 / lam z)) + Real.log (2 * f * j' * rd)))
    (hf : 1 ≤ f) (hj : 1 ≤ j') (hvr : 1 ≤ vr) (hrd : 1 ≤ rd)
    (mean : ∫⁻ t in S, ENNReal.ofReal (Real.log (vr ^ (-(1 / 2 : ℝ)) / lam t)) * ENNReal.ofReal (d t) ∂m ≤
      3 * ∫⁻ t in S, ENNReal.ofReal (d t) ∂m) :
    IntegrableOn d S m ∧ 0 < ∫ t in S, d t ∂m ∧ IntegrableOn (fun t => U t * d t) S m ∧
      ∫ t in S, U t * d t ∂m ≤
        f * j' * (6 + Real.log vr + Real.log (2 * f * j' * rd)) * ∫ t in S, d t ∂m := by
  set w : X → ℝ≥0∞ := fun t => ENNReal.ofReal (d t) with hw
  have hwm : Measurable w := hd.ennreal_ofReal
  have hwlt : ∀ᵐ x ∂(m.restrict S), w x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  set V : ℝ≥0∞ := ∫⁻ t in S, w t ∂m with hV
  set ρ : Measure X := (m.restrict S).withDensity w with hρ
  have hρuniv : ρ Set.univ = V := by
    rw [hρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set ν : Measure X := V⁻¹ • ρ with hν
  have hprob : IsProbabilityMeasure ν :=
    ⟨by simp [hν, hρuniv, ENNReal.inv_mul_cancel h0 hT]⟩
  have hinv0 : V⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hT
  have hinvT : V⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have hdnn : ∀ x, 0 ≤ d x := fun x => (hdpos x).le
  have hwr : ∀ x, (w x).toReal = d x := fun x => ENNReal.toReal_ofReal (hdnn x)

  have hdint : Integrable d (m.restrict S) := by
    refine ⟨hd.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hdnn)]
    exact lt_top_iff_ne_top.2 hT
  have hdval : ∫ t in S, d t ∂m = V.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hdnn) hd.aestronglyMeasurable]
  have hVpos : 0 < V.toReal := ENNReal.toReal_pos h0 hT

  set r : ℝ := vr ^ (-(1 / 2 : ℝ)) with hr
  set L : X → ℝ := fun z => max 0 (Real.log (r / lam z)) with hL
  have hLm : Measurable L := measurable_const.max (Real.measurable_log.comp (lam_meas.const_div r))
  have hLnn : ∀ z, 0 ≤ L z := fun z => le_max_left _ _
  have hLof : ∀ z, ENNReal.ofReal (L z) = ENNReal.ofReal (Real.log (r / lam z)) := fun z => by
    rcases le_total 0 (Real.log (r / lam z)) with h | h
    · simp only [hL, max_eq_right h]
    · simp only [hL, max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  have hlin : ∀ g : X → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂ν = V⁻¹ * ∫⁻ x in S, w x * g x ∂m := fun g hg => by
    rw [hν, lintegral_smul_measure, hρ, lintegral_withDensity_eq_lintegral_mul _ hwm hg]
    rfl
  have hLle : ∫⁻ x, ENNReal.ofReal (L x) ∂ν ≤ 3 := by
    rw [hlin _ hLm.ennreal_ofReal]
    have e : ∫⁻ x in S, w x * ENNReal.ofReal (L x) ∂m ≤ 3 * V := by
      refine le_of_eq_of_le (lintegral_congr fun x => ?_) mean
      rw [hLof, mul_comm]
    calc V⁻¹ * ∫⁻ x in S, w x * ENNReal.ofReal (L x) ∂m ≤ V⁻¹ * (3 * V) := by gcongr
      _ = 3 := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel h0 hT, mul_one]
  have hLint : Integrable L ν := by
    refine ⟨hLm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hLnn)]
    exact lt_of_le_of_lt hLle (by simp)
  have hLmean : ∫ z, L z ∂ν ≤ 3 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hLnn) hLm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hLle)
  have H : MeanCuspWeight.Hyp ν U lam f j' vr rd :=
    { isProbability := hprob
      U_meas := U_meas
      lam_meas := lam_meas
      lam_pos := lam_pos
      U_nonneg := U_nonneg
      U_le := U_le
      one_le_f := hf
      one_le_j' := hj
      one_le_vr := hvr
      one_le_rd := hrd
      logPlus_integrable := hLint
      logPlus_mean := hLmean }
  have hbound := MeanCuspWeight.full X ν U lam f j' vr rd H

  have hvr0 : 0 < vr := lt_of_lt_of_le one_pos hvr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hvr0 _
  have hlogvr : 0 ≤ Real.log vr := Real.log_nonneg hvr
  have hlogr : Real.log r = -(1 / 2) * Real.log vr := Real.log_rpow hvr0 _
  have key : ∀ z, max 0 (Real.log (1 / lam z)) ≤ L z + 1 / 2 * Real.log vr := by
    intro z
    have hl := lam_pos z
    have e : Real.log (1 / lam z) = Real.log (r / lam z) + 1 / 2 * Real.log vr := by
      rw [Real.log_div one_ne_zero hl.ne', Real.log_div hr0.ne' hl.ne', hlogr, Real.log_one]
      ring
    refine max_le (by have := hLnn z; positivity) ?_
    rw [e]
    have : Real.log (r / lam z) ≤ L z := le_max_right _ _
    linarith
  have hfj : (0 : ℝ) ≤ (f : ℝ) * j' := by positivity
  have hUint : Integrable U ν := by
    have hg : Integrable (fun z => (f : ℝ) * j' * (2 * (L z + 1 / 2 * Real.log vr) +
        Real.log (2 * f * j' * rd))) ν :=
      (((hLint.add (integrable_const _)).const_mul 2).add (integrable_const _)).const_mul _
    refine hg.mono' U_meas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (U_nonneg z)]
    refine (U_le z).trans (mul_le_mul_of_nonneg_left ?_ hfj)
    linarith [key z]
  have hUρ : Integrable U ρ := (integrable_smul_measure hinv0 hinvT).1 hUint
  have hUd : Integrable (fun t => U t * d t) (m.restrict S) := by
    have := (integrable_withDensity_iff_integrable_smul' hwm hwlt).1 hUρ
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, hwr, mul_comm]
  have hval : ∫ z, U z ∂ν = (V.toReal)⁻¹ * ∫ t in S, U t * d t ∂m := by
    rw [hν, integral_smul_measure, hρ, integral_withDensity_eq_integral_toReal_smul hwm hwlt,
      ENNReal.toReal_inv, smul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, hwr, mul_comm]
  refine ⟨hdint, by rw [hdval]; exact hVpos, hUd, ?_⟩
  rw [hval, inv_mul_le_iff₀ hVpos] at hbound
  rw [hdval]
  linarith
end GlobalTheory.CompanionTheory.Ar.Cusp.BallMean
