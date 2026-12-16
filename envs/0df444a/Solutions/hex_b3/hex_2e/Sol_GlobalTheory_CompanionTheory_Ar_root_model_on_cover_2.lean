-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.root_model_on_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:33:18.758102+00:00
-- url     : https://prove2.me/submissions/614a6677-0f69-464c-bd35-96e8eace1521

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolutionStatement
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphicStatement
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_94.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PositiveHomogeneousPotentialStatement
import Definitions.hex_b2.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOnLogResolutionCorrStatement
import Definitions.hex_c0.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullbackStatement
import Definitions.hex_ec.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexedStatement
import Definitions.hex_d3.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDegreeCompositionStatement
import Definitions.hex_a2.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingRegularPushStatement
import Definitions.hex_e5.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingCoordsReindexedStatement
import Definitions.hex_74.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompDescentFirstStatement
import Definitions.hex_bd.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompDescentSecondStatement
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompDescentThirdStatement
import Definitions.hex_1a.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompDescentFourthStatement
import Definitions.hex_9d.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeReindexedCoordsStatement
import Definitions.hex_ba.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompDescentFifthStatement
import Definitions.hex_2d.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordFieldStatement
import Definitions.hex_1f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordsOverField
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Chg_coordsAt_orbit
import Theorems.hex_9b.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isBlockMap_blkV
import Theorems.hex_65.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isConj_pull
import Theorems.hex_19.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isConj_tensor
import Theorems.hex_ab.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isSmoothHerm_corr
import Theorems.hex_55.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isSmoothHerm_pull
import Theorems.hex_ef.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_stepLine
import Theorems.hex_ef.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_sub_orbit
import Theorems.hex_f5.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_sum_orbit
import Theorems.hex_75.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Chg_log_tensor_pull
import Theorems.hex_76.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Chg_mCoordIdeal_le_imageZ
import Theorems.hex_3d.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Chg_mem_abLocus_iff
import Theorems.hex_ab.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Chg_mem_mcPts_restr
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Chg_pullDeg_neg_sum
import Theorems.hex_6b.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Chg_restr_ne
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_f7.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_log_sub_orbit
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_95.hex_9f.Thm_GlobalTheory_Published_SemiAbelianHomExtension_generic
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_complex_points_iff_centres
import Theorems.hex_76.hex_db.Thm_GlobalTheory_T_degree_reindexed_coords
import Theorems.hex_53.hex_e1.Thm_GlobalTheory_T_dominating_coords_reindexed
import Theorems.hex_31.hex_66.Thm_GlobalTheory_T_dominating_regular_push
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_T_exists_analytic_log_resolution
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_T_flat_on_log_resolution_corr
import Theorems.hex_fd.hex_29.Thm_GlobalTheory_T_hodge_comp_descent_fifth
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_T_hodge_comp_descent_first
import Theorems.hex_78.hex_1d.Thm_GlobalTheory_T_hodge_comp_descent_fourth
import Theorems.hex_2b.hex_63.Thm_GlobalTheory_T_hodge_comp_descent_second
import Theorems.hex_85.hex_ee.Thm_GlobalTheory_T_hodge_comp_descent_third
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_T_hodge_cpt_birational_arith_var
import Theorems.hex_b3.hex_00.Thm_GlobalTheory_T_holomorphic_degree_composition
import Theorems.hex_11.hex_53.Thm_GlobalTheory_T_log_resolution_functorial_holomorphic
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_T_log_resolution_potential_pullback
import Theorems.hex_e7.hex_a1.Thm_GlobalTheory_T_log_resolution_reindexed
import Theorems.hex_d4.hex_bf.Thm_GlobalTheory_T_positive_homogeneous_potential
import Theorems.hex_02.hex_c1.Thm_GlobalTheory_T_root_origin_coord_field
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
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
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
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
import Theorems.hex_67.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_dualMap_comp__a3cb465c9404
import Theorems.hex_d8.hex_19.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_finrank_comp__207a073207b8
import Theorems.hex_a1.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_spMap_comp__848623ba2e37
import Theorems.hex_5d.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_comp__97dcc47fb3a7
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_ca.hex_55.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_tensor_4ba53c5a7da7
import Theorems.hex_50.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothHerm_tensor_0e83f230e265
import Theorems.hex_6c.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_isSmoothHerm_pull_5a64331131e6
import Theorems.hex_9c.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_pull_c9953dbb0544
import Theorems.hex_b0.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_tensor_0936e44f2d46
import Theorems.hex_7c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_tensor_388239f11d06
import Theorems.hex_b2.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardArithIntersection_isSmoothHerm_pull_a18a49e18ba9
import Theorems.hex_af.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_tensor_ef70dcc84f59
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_09.hex_12.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_line_ae198cc5be7f
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_6f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_blkV
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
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
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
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
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys) (R : Top.RootModel (CMType H) (D.p + D.q)) (o : RootOrigin Y ∅ R Fx) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (bk : R.K → K) (bx : ∀ k, R.ι k ≃ J (bk k)) (i : R.Ω →+* Ω) (𝔐 : HodgeCpt Y S y) (h : 𝔐.X ⟶ o.𝔐.X) (Fl : 𝔐.Flag) (xdeg : RootIx D → K → ℤ) (e : RootIx D → Ω), o.Fl.deg = 1 → Cmp.IsEmbedded o.Re.R.A R.P o.Re.R.U o.Re.R.lift → Function.Bijective o.Re.π → Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (R.y ⟨k, a⟩)) → GlobalTheory.CompanionTheory.Ar.Dominates 𝔐.ξ o.𝔐.ξ h i → 𝔐.f = h ≫ o.𝔐.f → 𝔐.cst = i.comp o.𝔐.cst → (∀ s a, (𝔐.M.pt (Fl.b s a)).left ≫ 𝔐.m.φ = spMap (dualMap i) ≫ (o.𝔐.M.pt (o.Fl.b s a)).left ≫ o.𝔐.m.φ) → (letI := i.toAlgebra; Module.finrank R.Ω Ω = Fl.deg) → Fl.RootLines xdeg e → 𝔐.OmVB → SmoothGenericFibreM y → ∃ (RM : Top.RootModel (CMType H) (D.p + D.q)) (o' : RootOrigin Y S RM Fx), o'.𝔐.OmVB ∧ o'.𝔐.R = 𝔐.R ∧ o'.Re.J = ⊤ ∧ ∃ _ : Algebra ℚ RM.Ω, SmoothGenericFibreM RM.y := by
  intro hG E _ _ _ H D l Xo c Y Sys Fx R o S Ω _ _ K _ J _ y bk bx i 𝔐 h Fl xdeg e hdeg1 hemb hbij hbk hy hd hf hcst
    hfl hfin hlines hom hsm
  have hβ : Function.Injective (algebraMap (𝓞 c.F) c.F) := RingOfIntegers.coe_injective
  have hv := isBlockMap_blkV bx hbk
  haveI : Nonempty K := ⟨bk o.k₀⟩
  obtain ⟨hbir, harith⟩ := GlobalTheory.T.hodge_cpt_birational_arith_var E H D l Xo c _ _ Y S Ω K J y 𝔐 Fl hβ
  have harith' : IsArithVar (mCoordIdeal y) (Top.dimFl (CMType H) (D.p + D.q) + 1) := harith
  obtain ⟨R'⟩ := GlobalTheory.T.exists_analytic_log_resolution K J Ω y _ harith' hsm
  have hP₀ : ¬ (⊤ : Ideal (MRing R.ι)) ≤ mCoordIdeal R.y := fun h' =>
    R.arith.2.1.1.ne_top (top_le_iff.1 h')
  have hle : mCoordIdeal R.y ≤ imageZ (blkV bk bx) (mCoordIdeal y) := mCoordIdeal_le_imageZ i bx hy
  let R₀ : AnLogRes (mCoordIdeal R.y) ⊤ (Top.dimFl (CMType H) (D.p + D.q)) := withTop o.Re.R hP₀ hemb
  obtain ⟨hh, hholo, horb⟩ := GlobalTheory.T.log_resolution_functorial_holomorphic R.K R.ι K J bk (blkV bk bx) (mCoordIdeal R.y) (mCoordIdeal y) ⊤ _ _ R₀ R' hv hle
  have hdpos : 0 < Fl.deg := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h0, -⟩ := Fl.generic
    exact h0
  obtain ⟨br₀, hdeg₀⟩ := GlobalTheory.T.log_resolution_reindexed R.K K R.ι J R.Ω Ω R.y y bk bx i _ Fl.deg R₀ R' hh hbk hy R.arith harith'
    R.birational hbir hholo horb hfin hdpos
  obtain ⟨hholoπ, hdeg⟩ := GlobalTheory.T.holomorphic_degree_composition _ Fl.deg Sys.X o.Re.R.X R'.X Sys.A o.Re.R.A R'.A o.Re.π hh br₀ o.Re.holo hbij
    hholo hdeg₀
  obtain ⟨hreg, hrefl, hval⟩ := GlobalTheory.T.dominating_regular_push 𝔐.X o.𝔐.X Ω R.Ω 𝔐.ξ o.𝔐.ξ h i hd 𝔐.tie.gen
  have hval' : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) (a : R.Ω) (r : ℂ), ValAt o.𝔐.ξ (z ≫ h) a r → ValAt 𝔐.ξ z (i a) r :=
    fun z a r => hval z a r (𝔐.all _)
  have hco := GlobalTheory.T.dominating_coords_reindexed 𝔐.X o.𝔐.X Ω R.Ω 𝔐.ξ o.𝔐.ξ h i R.K K R.ι J R.y y bk bx hd o.𝔐.tie 𝔐.all hy hval'
  have hcov : IsCovOf o.𝔐 𝔐 i h := ⟨hd, hf, hcst⟩
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := GlobalTheory.T.hodge_comp_descent_first E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl hβ hcov hfl
  have hgen : GenPull o.Fl Fl i hd :=
    GlobalTheory.T.hodge_comp_descent_second E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl j hreg hj1 hj2 hj3 hj4
  have hnorm : NormPull o.Fl Fl i h :=
    GlobalTheory.T.hodge_comp_descent_third E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl j inferInstance hreg hj1 hj2 hj3 hj4 hj5
  have hab := mem_abLocus_iff o.𝔐 𝔐 h hf
  have hT : ∀ r : RootIx D, ∃ T : HermLine J, T.a = xdeg r - pullDeg bk (R.xdeg r) ∧ IsSmoothHerm T ∧
      IsConjInvariantH T ∧ IsFlatOn R' T ∧ IsRatio 𝔐.ξ y R.y bk bx i (xdeg r) (R.xdeg r) (e r) (o.e r) T.h := by
    intro r
    have hu := GlobalTheory.T.hodge_comp_descent_fourth E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl bk bx (xdeg r) (R.xdeg r)
      (e r) (o.e r) r hβ inferInstance hy hgen (o.lines r) (hlines r) hrefl hreg hco
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := GlobalTheory.T.degree_reindexed_coords 𝔐.X Ω R.Ω 𝔐.ξ i R.K K R.ι J R.y y bk bx (xdeg r) (R.xdeg r) (e r) (o.e r)
      𝔐.tie 𝔐.all hbk hy hu
    obtain ⟨T, t1, t2, t3, t4, t5⟩ := GlobalTheory.T.positive_homogeneous_potential K J _ _ R' _ φ h1 h2 h3 h4
    refine ⟨T, t1, t2, t3, t5, fun z w hw c c₀ hc hc₀ => ?_⟩
    have hm : w ∈ mcPts (mCoordIdeal y) := (GlobalTheory.T.complex_points_iff_centres 𝔐.X Ω 𝔐.ξ K J y 𝔐.tie w).2 ⟨z, 𝔐.all _, hw⟩
    rw [t4 w hm]
    exact h5 z w hw c c₀ hc hc₀
  choose T hTa hTs hTc hTf hTr using hT
  have hmem : ∀ z ∈ mcPts (mCoordIdeal y), (fun p => z (blkV bk bx p)) ∈ mcPts (mCoordIdeal R.y) :=
    fun z hz => mem_mcPts_restr hv hle hz
  have hlift : ∀ x, ∀ k, ∃ a, R'.lift x x ⟨k, a⟩ ≠ 0 := fun x => (R'.mem x x (R'.mem_U x)).1
  have hlift₀ : ∀ x k, ∃ a, R'.lift x x (blkV bk bx ⟨k, a⟩) ≠ 0 := fun x => restr_ne hv (hlift x)
  have horb' : ∀ x, SameOrbit (o.Re.R.lift (hh x) (hh x)) (fun p => R'.lift x x (blkV bk bx p)) := horb
  let RM : Top.RootModel (CMType H) (D.p + D.q) :=
    { K := K, «ι» := J, Ω := Ω, y := y, arith := harith', birational := hbir, xdeg := xdeg
      x := fun t r => (pullHerm hv (R.x t r)).tensor (T r)
      x_deg := fun t r => by
        show pullDeg bk (R.x t r).a + (T r).a = xdeg r
        rw [R.x_deg, hTa]
        abel
      x_smooth := fun t r => isSmoothHerm_tensor (isSmoothHerm_pull hv (R.x_smooth t r)) (hTs r)
      x_conj := fun t r => isConj_tensor (isConj_pull hv (R.x_conj t r)) (hTc r)
      kA := R.kA, kA_pos := R.kA_pos
      A := pullHerm hv R.A
      A_smooth := isSmoothHerm_pull hv R.A_smooth
      A_conj := isConj_pull hv R.A_conj
      δ := Module.finrank ℚ c.F * Fl.deg
      δ_pos := Nat.mul_pos (Nat.pos_of_ne_zero fun h0 => by
        have h1 := R.δ_pos
        rw [o.δ_eq, h0, zero_mul] at h1
        exact lt_irrefl _ h1) hdpos }
  let Re' : PB.Realis Sys (mCoordIdeal y) :=
    { arith := harith', J := ⊤, R := R', π := o.Re.π ∘ hh, holo := hholoπ, deg := Fl.deg, deg_pos := hdpos
      br := o.Re.π '' br₀, degree := hdeg
      ref := fun a => (pullHerm hv (o.Re.ref a)).tensor (corr T a)
      ref_smooth := fun a => isSmoothHerm_tensor (isSmoothHerm_pull hv (o.Re.ref_smooth a)) (isSmoothHerm_corr hTs a)
      ref_pot := fun a => GlobalTheory.T.log_resolution_potential_pullback R.K K R.ι J bk (blkV bk bx) _ _ _ _ _ o.Re.R R' Sys.X Sys.A (Sys.th a) (o.Re.ref a)
        (corr T a) o.Re.π o.Re.holo hh hv hholoπ.1 hholo horb' (o.Re.ref_pot a) (GlobalTheory.T.flat_on_log_resolution_corr K J _ _ _ R' _ _ T hTf a)
      line := fun a t => (pullHerm hv (o.Re.line a t)).tensor (corr T a)
      line_deg := fun a t => by
        show pullDeg bk (o.Re.line a t).a + (corr T a).a = pullDeg bk (o.Re.ref a).a + (corr T a).a
        rw [o.Re.line_deg]
      line_smooth := fun a t h0 h1 => isSmoothHerm_tensor (isSmoothHerm_pull hv (o.Re.line_smooth a t h0 h1))
        (isSmoothHerm_corr hTs a)
      line_eq := fun a t h0 h1 x => by
        have e1 := o.Re.line_eq a t h0 h1 (hh x)
        have e2 := log_sub_orbit (o.Re.line_deg a t) (horb' x) (hlift₀ x)
        rw [log_tensor_pull hv _ _ (hlift x), log_tensor_pull hv _ _ (hlift x)]
        show _ = _ + Sys.phT a t (o.Re.π (hh x))
        linarith }
  have hsing : ∀ r, ((pullHerm hv (o.sing r)).tensor (T r)).a = xdeg r := fun r => by
    show pullDeg bk (o.sing r).a + (T r).a = xdeg r
    rw [o.sing_deg, hTa]
    abel
  have hInt : ∀ z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X, 𝔐.Interior z ↔ o.𝔐.Interior (z ≫ h) := fun z => hab (centre z)
  let o' : RootOrigin Y S RM Fx :=
    { 𝔐 := 𝔐, Fl := Fl, g := i.comp o.g
      g_over := by
        have hd' : 𝔐.ξ ≫ h = spMap i ≫ o.𝔐.ξ := hd
        rw [hf, ← Category.assoc, hd', Category.assoc, o.g_over, spMap_comp', Category.assoc]
      g_flag := fun s a => by
        rw [hfl s a, o.g_flag s a, dualMap_comp', spMap_comp', Category.assoc]
      g_deg := by
        have e1 := finrank_comp' o.g i
        have e2 := o.g_deg
        rw [hdeg1] at e2
        rw [e2, _root_.one_mul] at e1
        exact e1.trans hfin
      g_const := fun a ha => by
        obtain ⟨b, hb⟩ := o.g_const a ha
        exact ⟨b, by rw [hcst]; simp [hb]⟩
      δ_eq := rfl
      e := e, lines := hlines
      sing := fun r => (pullHerm hv (o.sing r)).tensor (T r)
      sing_deg := hsing
      hodge := fun r => GlobalTheory.T.hodge_comp_descent_fifth E H D l Xo c _ _ Y ∅ S R.Ω Ω R.K K R.ι J R.y y o.𝔐 𝔐 i h hd o.Fl Fl bk bx hv r (xdeg r)
        (R.xdeg r) (e r) (o.e r) (o.sing r) (T r) hβ inferInstance hy hgen hnorm hval' hco (fun z => (hInt z).1) (hlines r).1
        (o.sing_deg r) (hTa r) (hTr r) (o.hodge r)
      k₀ := bk o.k₀
      ix := o.ix.trans (bx o.k₀)
      y_eq := fun a => by
        show y ⟨bk o.k₀, bx o.k₀ (o.ix a)⟩ = i (o.g (Fx.yf a))
        rw [hy, o.y_eq]
      kA_eq := o.kA_eq
      A_deg := by
        constructor
        · show pullDeg bk R.A.a (bk o.k₀) = 1
          rw [pullDeg, hbk.extend_apply]
          exact o.A_deg.1
        · intro k hk
          show pullDeg bk R.A.a k = 0
          by_cases h' : ∃ a, bk a = k
          · obtain ⟨a, rfl⟩ := h'
            rw [pullDeg, hbk.extend_apply]
            exact o.A_deg.2 a fun e' => hk (by rw [e'])
          · rw [pullDeg, Function.extend_apply' _ _ _ h']
            rfl
      A_h := fun z hz => o.A_h _ (hmem z hz)
      eff := GlobalTheory.T.root_origin_coord_field E H D l Xo c _ _ Y Sys Fx R ∅ S o Ω K J y bk bx 𝔐 i h hd Fl xdeg e hy hgen hlines hrefl hreg hab
      Re := Re', Re_deg := rfl
      π_pt := fun x => by
        obtain ⟨a₀, ha₀⟩ := o.π_pt (hh x)
        obtain ⟨c', hc', hw⟩ := horb' x
        refine ⟨(c' o.k₀)⁻¹ * a₀, funext fun i' => ?_⟩
        have e1 := congrFun ha₀ i'
        simp only [Pi.smul_apply, smul_eq_mul] at e1
        rw [hw] at e1
        have e2 : c' o.k₀ * R'.lift x x ⟨bk o.k₀, bx o.k₀ (o.ix i')⟩ = a₀ * Fx.pt (o.Re.π (hh x)) i' := e1
        show R'.lift x x ⟨bk o.k₀, bx o.k₀ (o.ix i')⟩ = (c' o.k₀)⁻¹ * a₀ * Fx.pt (o.Re.π (hh x)) i'
        rw [_root_.mul_assoc, ← e2, inv_mul_cancel_left₀ (hc' o.k₀)]
      interior := fun x z hz => by
        have h1 : CoordsAt o.𝔐.ξ R.y (z ≫ h) (o.Re.R.lift (hh x) (hh x)) := coordsAt_orbit (hco z _ hz) (horb' x)
        exact (hInt z).trans (o.interior (hh x) (z ≫ h) h1)
      fund_deg := fun τ a => by
        show pullDeg bk (o.Re.ref (some (τ, a))).a + (stepLine (fun k => T (τ, k)) a).a = -∑ k ∈ Finset.Iic a, xdeg (τ, k)
        rw [o.fund_deg, pullDeg_neg_sum hbk]
        funext k
        simp only [stepLine, hTa, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
        show _ = -∑ k' ∈ Finset.Iic a, xdeg (τ, k') k
        ring
      fund_sing := fun τ a x hx => by
        have e1 := o.fund_sing τ a (hh x) hx
        have hab' : (o.Re.ref (some (τ, a))).a = -∑ k ∈ Finset.Iic a, (o.sing (τ, k)).a := by
          rw [o.fund_deg]
          simp only [o.sing_deg]
        have e2 := log_sum_orbit (Finset.Iic a) hab' (horb' x) (hlift₀ x)
        show Real.log (((pullHerm hv (o.Re.ref (some (τ, a)))).tensor (stepLine (fun k => T (τ, k)) a)).h (R'.lift x x)) +
            Sys.ph (some (τ, a)) (o.Re.π (hh x)) =
          -∑ k ∈ Finset.Iic a, Real.log (((pullHerm hv (o.sing (τ, k))).tensor (T (τ, k))).h (R'.lift x x))
        rw [log_tensor_pull hv _ _ (hlift x), log_stepLine _ _ (hlift x)]
        simp only [log_tensor_pull hv _ _ (hlift x), Finset.sum_add_distrib]
        linarith
      fund_reg := fun τ a t h0 h1 z hz => by
        have hz' : z ∈ mcPts (mCoordIdeal y) := hz
        have e1 := o.fund_reg τ a t h0 h1 _ (hmem z hz')
        show Real.log (((pullHerm hv (o.Re.line (some (τ, a)) t)).tensor (stepLine (fun k => T (τ, k)) a)).h z) =
          -∑ k ∈ Finset.Iic a, Real.log (((pullHerm hv (R.x t (τ, k))).tensor (T (τ, k))).h z)
        rw [log_tensor_pull hv _ _ hz'.1, log_stepLine _ _ hz'.1]
        simp only [log_tensor_pull hv _ _ hz'.1, Finset.sum_add_distrib]
        linarith
      ref_none := by
        refine ⟨?_, fun z hz => ?_⟩
        · show pullDeg bk (o.Re.ref none).a + 0 = pullDeg bk R.A.a
          rw [o.ref_none.1, add_zero]
        · show (o.Re.ref none).h (fun p => z (blkV bk bx p)) * 1 = R.A.h fun p => z (blkV bk bx p)
          rw [_root_.mul_one]
          exact o.ref_none.2 _ (hmem z hz) }
  exact ⟨RM, o', hom, rfl, rfl, inferInstance, hsm⟩
end GlobalTheory.CompanionTheory.Ar
