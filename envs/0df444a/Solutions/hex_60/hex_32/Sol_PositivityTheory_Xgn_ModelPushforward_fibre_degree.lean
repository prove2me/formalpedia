-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.fibre_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:44:50.262571+00:00
-- url     : https://prove2.me/submissions/56c966dc-5d7e-40fb-b40c-9642edf7bab9

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_b2.hex_e9.Thm_PositivityTheory_Xgn_ModelPushforward_qm_eq_zero
import Theorems.hex_e9.hex_46.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_proj
import Theorems.hex_ee.hex_a8.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_local_sum
import Theorems.hex_ea.hex_94.Thm_PositivityTheory_Xgn_ModelPushforward_loc_facts
import Theorems.hex_71.hex_ae.Thm_PositivityTheory_Xgn_ModelPushforward_divCycle_supp
import Theorems.hex_bc.hex_50.Thm_PositivityTheory_Xgn_ModelPushforward_divCycle_nonneg
import Theorems.hex_b9.hex_0e.Thm_PositivityTheory_Xgn_ModelPushforward_proj_rr
import Theorems.hex_0a.hex_c2.Thm_PositivityTheory_Xgn_ModelPushforward_mem_special
import Theorems.hex_87.hex_21.Thm_PositivityTheory_Xgn_ModelPushforward_C_mem_comap
import Theorems.hex_f4.hex_b3.Thm_PositivityTheory_Xgn_ModelPushforward_special_mp
import Theorems.hex_d8.hex_9f.Thm_PositivityTheory_Xgn_ModelPushforward_eq_of_comap_eq
import Theorems.hex_c9.hex_43.Thm_PositivityTheory_Xgn_ModelPushforward_relDeg_eq
import Theorems.hex_cb.hex_7d.Thm_PositivityTheory_Xgn_ModelPushforward_fibre_minimal
import Theorems.hex_ea.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ConeLocalFlat_proof_8b24a34bf955
import Theorems.hex_5f.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ConeLocalLength_proof_35f32fadaed3
import Theorems.hex_94.hex_55.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ConePolyLocalization_proof_a31237763a2c
import Theorems.hex_cd.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ConeVarInj_proof_fde2d247f0c8
import Theorems.hex_72.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ConeVarNumerator_proof_f5ccf64c0518
import Theorems.hex_8c.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ConeVarSurj_proof_3a88b7dc50b1
import Theorems.hex_73.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ConeVarUnit_proof_10ecc2f1f6fa
import Theorems.hex_19.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ContractRelDimLe_proof_46b509c2b5c3
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_69.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocDim_proof_15c71463fe30
import Theorems.hex_4a.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocFrac_proof_52da8c49b8a4
import Theorems.hex_f2.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocLocal_proof_cef87c63a8fc
import Theorems.hex_ff.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocLocalize_proof_06a2ff5a902a
import Theorems.hex_d9.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocNoetherian_proof_48c123346221
import Theorems.hex_f9.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocQuot_proof_f2e3f8a36e28
import Theorems.hex_10.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocResidue_proof_c1792c9c7dad
import Theorems.hex_85.hex_27.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocSeparate_proof_f6f02dc0b6c1
import Theorems.hex_18.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocUnits_proof_9a6152e38984
import Theorems.hex_fa.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocalRing_proof_0d5be8a28901
import Theorems.hex_3e.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleMinimal_proof_47741daf48e4
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_2e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForwardLocal_proof_334d1d8f2e1d
import Theorems.hex_5c.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForward_proof_9e976d16f87d
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_52.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_FibreFinite_proof_e5ac3cafe5ef
import Theorems.hex_52.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_FibreNonempty_proof_5257e5f5ea1f
import Theorems.hex_cc.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_FibreRelDim_proof_6cc805e00ea7
import Theorems.hex_54.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_FiniteAlgebraLengthSum_proof_0bd46f3576aa
import Theorems.hex_db.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_FunctionFieldFinite_proof_231451df1128
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_c1.hex_39.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_LocalIntegralClosureFinite_proof_0a2405da4010
import Theorems.hex_3f.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_LocalizedQuotientLength_proof_b6d8f9da3bbc
import Theorems.hex_2e.hex_86.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MChartDehomog_proof_bb4a81b4cd4b
import Theorems.hex_9e.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MChartHomog_proof_29d23d70cc5a
import Theorems.hex_fc.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MChartLocDim_proof_f61b21d2b299
import Theorems.hex_93.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MChartTrdeg_proof_c8568626b846
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_c8.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_NoetherIntegralClosureFinite_proof_fe8e972c5744
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_45.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalFiniteRank_proof_9f2f42e18824
import Theorems.hex_9d.hex_df.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalFinite_proof_43b7afa20e7a
import Theorems.hex_45.hex_95.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalIntegral_proof_163b9eb34ea3
import Theorems.hex_d4.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalLengthSum_proof_0000ece1d41e
import Theorems.hex_24.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalLength_proof_7efb016d02f1
import Theorems.hex_43.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalMaxIdeals_proof_e44355388f30
import Theorems.hex_22.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalResidueLength_proof_25f72b584279
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_5c.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ValuativeCentre_proof_c09c88730263
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_6e.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AdditivityInDivisor_proof_1ce6ffe9ac45
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_5b.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AvoidingFormExists_proof_39d2ee9f3bcd
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_7d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpDecomposition_proof_b4e6cb9e488f
import Theorems.hex_6c.hex_33.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpInvariance_proof_ab77533650ef
import Theorems.hex_f3.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpModel_proof_fb0e574579b4
import Theorems.hex_c3.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpReduction_proof_fb534c2b504e
import Theorems.hex_f4.hex_33.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpVerticalFibre_proof_8d7c9a4ec65f
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_a6.hex_df.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CommonFactorInduction_proof_c80f425604e4
import Theorems.hex_b9.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CommonFactorRemoval_proof_489bddc0f15e
import Theorems.hex_28.hex_22.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ComponentDim_proof_689d3a72ffec
import Theorems.hex_9c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_proof_387d54420c16
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_51.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByEffectiveDivisor_proof_d4a5ba733edb
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_1a.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_proof_010201f3d63e
import Theorems.hex_8f.hex_54.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleHomLoc_proof_965f57ab2849
import Theorems.hex_80.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_proof_5282581d8898
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivisorIdealCycle_proof_f9da915d67e9
import Theorems.hex_cb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveCase_proof_2840aa95fc22
import Theorems.hex_53.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveShift_proof_646ba4495f03
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_78.hex_26.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ExcessPositive_proof_9cd724e3774f
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_3d.hex_86.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleChartSection_proof_d02a86799748
import Theorems.hex_7e.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleCut_proof_e41d5e698594
import Theorems.hex_f7.hex_af.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleDim_proof_85bf5830a4d0
import Theorems.hex_ce.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBase_proof_ad7cdc961f1f
import Theorems.hex_45.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundlePullbackVanish_proof_5caaeabd1ade
import Theorems.hex_8d.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionDiv_proof_1d2615c47d14
import Theorems.hex_34.hex_07.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_proof_3ddfc0cc3c4b
import Theorems.hex_e5.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagIndependence_proof_ddcde7729c45
import Theorems.hex_2c.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagLineDegree_proof_ce4d1771c4b3
import Theorems.hex_28.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagLineSection_proof_30cab09885d0
import Theorems.hex_88.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_proof_721ec022f47c
import Theorems.hex_5e.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_proof_f8c74c67c7b2
import Theorems.hex_da.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimGe_proof_0b250c56ce6b
import Theorems.hex_1e.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_proof_2daf7a7447fa
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_75.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDim_proof_b3053cf7626b
import Theorems.hex_4e.hex_01.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_proof_18c0626f7a7a
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_99.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingDimLe_proof_8968aad88494
import Theorems.hex_26.hex_15.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingIsLocal_proof_8e011bebbdfd
import Theorems.hex_27.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingLocal_proof_56cc4fc2aa55
import Theorems.hex_1b.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingMem_proof_dab172b54b86
import Theorems.hex_34.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingNoetherian_proof_9857bc3e5586
import Theorems.hex_8d.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HorizontalAvoidingForm_proof_d9953d4d60b8
import Theorems.hex_09.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmPairFlagIndependence_proof_d16d86c49fc2
import Theorems.hex_df.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_proof_325536bdb97b
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_ab.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_LeftExpansion_proof_1e14fe6ae82d
import Theorems.hex_94.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_LeftSideAdditiveInDegree_proof_32a37369a92b
import Theorems.hex_62.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_LeftTermSupport_proof_7ad02b8206ae
import Theorems.hex_7e.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_LocalCoefficient_proof_4a0885efa8b0
import Theorems.hex_0d.hex_68.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_proof_60a444887d99
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_3d.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtOfSaturated_proof_3b9b4f261e9d
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_66.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_NoCommonComponentCase_proof_dd76019d14e5
import Theorems.hex_5a.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_NumericalSegre_proof_cb3426470abf
import Theorems.hex_7f.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairCocycle_proof_17efe15c2763
import Theorems.hex_c0.hex_34.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberExpansionIndependence_proof_d4ed5547ffa0
import Theorems.hex_be.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PointIdealMultiProj_proof_6278ab9221cf
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_1c.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ProjIdealFormValue_proof_793669600b5a
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_31.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_proof_61b56da860aa
import Theorems.hex_9e.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RightExpansion_proof_2c96082a6f96
import Theorems.hex_5f.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RightSideMultiplicativeInForm_proof_f8bb716b9687
import Theorems.hex_a4.hex_73.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ScalarQuotient_proof_a0b3ec6641fb
import Theorems.hex_b4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ShiftByUniformiser_proof_6c6707f798bb
import Theorems.hex_c9.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpanBundleDim_proof_5e9e6e286e45
import Theorems.hex_73.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpanBundleTrdegGe_proof_65495b04fd26
import Theorems.hex_5d.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpanBundleTrdegLe_proof_f7c6889d19f6
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_1c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_proof_5536281ab8d6
import Theorems.hex_78.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SubQuotient_proof_e6af52f4a40d
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_a6.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SymmetricSpanHsymm_proof_9ad40062bb1c
import Theorems.hex_b7.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TautologicalCase_proof_762397c2c091
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_81.hex_13.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TruncSpecialize_proof_b84cd2e9dce1
import Theorems.hex_ea.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TwistedDualGensSpan_proof_984f8b2ec229
import Theorems.hex_fc.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_proof_3d83087b97ab
import Theorems.hex_aa.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VNumCut_proof_f5762dd5c253
import Theorems.hex_3c.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VertCutEff_proof_21ed5a66273a
import Theorems.hex_4c.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorsCommute_proof_79421367f623
import Theorems.hex_da.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_ne_zero_facts_17d796702cc2
import Theorems.hex_75.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_nonneg_953ee450d2f8
import Theorems.hex_d6.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_powMonomial_71414389f897
import Theorems.hex_b5.hex_48.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_lt_of_two_drops_d1b4e074841d
import Theorems.hex_f7.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_powMonomial_not_mem_390e62bd3aa2
import Theorems.hex_f8.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_proof_ad84518a0f0a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
open GroundTheory.Heights₂.Heights.FieldNumbers
variable {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] {j : K ↪ K'}
  {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {P' : Ideal (MRing ι' O)} {d : ℕ} {c : K → ℕ} {f : MRing (fun k => ι' (j k)) O}
  {W : Ideal (MRing (fun k => ι' (j k)) O)}
open Classical
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution (hϖ : Irreducible ϖ) (hP' : IsModelOver P' d)
    (hP : IsModelOver (P'.comap (rr j ι' O)) d) (hf : IsMultiHomog f c)
    (hfP : f ∉ P'.comap (rr j ι' O)) (hϖW : (C ϖ : MRing (fun k => ι' (j k)) O) ∈ W)
    (hW : divCycle (P'.comap (rr j ι' O)) f W ≠ 0) {L : Type} [Field L] (φ : MRing ι' O →+* L)
    (hφ : ∀ F b, IsMultiHomog F b → (φ F = 0 ↔ F ∈ P')) :
    (∑ᶠ W' : Ideal (MRing ι' O), if W'.comap (rr j ι' O) = W then
        divCycle P' (rr j ι' O f) W' * (srd j W' : ℤ) else 0) =
      (((ffield (φ.comp (rr j ι' O))).relfinrank (ffield φ) : ℕ) : ℤ) *
        divCycle (P'.comap (rr j ι' O)) f W := by
  obtain ⟨hmin, hrel⟩ := divCycle_supp hW
  have hr := proj_rr j ι' O
  obtain ⟨τ, hτ⟩ := hr.hom
  obtain ⟨hWp, -, hPW, hWh⟩ := divCycle_ne_zero_facts hP.multiProj.multiHomog hf hW
  have hWmp : IsMultiProjPrime W := ⟨hWp, hWh, hrel⟩
  let 𝒲 : Set (Ideal (MRing ι' O)) :=
    {W' | IsMultiProjPrime W' ∧ P' ≤ W' ∧ W'.comap (rr j ι' O) = W}
  have hm : ∀ W' ∈ 𝒲, W' ∈ (P' ⊔ Ideal.span {rr j ι' O f}).minimalPrimes := fun W' h =>
    fibre_minimal hϖ hP' hP hf hfP hϖW hW h.1 h.2.1 h.2.2
  have S : Setup φ P' 𝒲 := ⟨hP'.multiProj, hφ,
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset hm, fun _ h => h.1, fun _ h => h.2.1⟩
  let _ : Fintype 𝒲 := S.fin.fintype
  have hfib : ∀ W' ∈ 𝒲, W'.comap (rr j ι' O) ∈ ({W} : Set _) := fun _ h => h.2.2
  have hy : ∀ y, IsMultiProjPrime y → P' ≤ y → y.comap (rr j ι' O) ≤ W → y = P' ∨ y ∈ 𝒲 := by
    intro y hy hPy hyW
    by_cases h1 : y.comap (rr j ι' O) = W
    · exact Or.inr ⟨hy, hPy, h1⟩
    refine Or.inl (eq_of_comap_eq hP' hP hy hPy ?_)
    by_contra h2
    have := hy.isPrime
    have := hP.multiProj.isPrime
    have d1 := DimStrictDrop.proof _ _ W (lt_of_le_of_ne hyW h1)
    have d2 := DimStrictDrop.proof _ (P'.comap (rr j ι' O)) (y.comap (rr j ι' O))
      (lt_of_le_of_ne (Ideal.comap_mono hPy) (Ne.symm h2))
    rw [hP.dim, show d + 1 + Fintype.card K = (d + Fintype.card K) + 1 by omega] at d2
    have d3 := lt_of_two_drops d1 d2
    rw [ComponentDim.proof O ϖ hϖ K _ _ d hP c f hf hfP W hW hϖW] at d3
    exact lt_irrefl _ d3
  have hanti : ∀ W₁ ∈ 𝒲, ∀ W₂ ∈ 𝒲, W₁ ≤ W₂ → W₁ = W₂ := fun W₁ h₁ W₂ h₂ h =>
    le_antisymm h ((hm W₂ h₂).2 (hm W₁ h₁).1 h)
  obtain ⟨i, hi⟩ := powMonomial_not_mem hWp hrel c
  have hg := isMultiHomog_powMonomial (R := O) c i
  set g : MRing (fun k => ι' (j k)) O := powMonomial c i
  have S₀ := S.proj hr hWmp hPW
  have hg0 : φ (rr j ι' O g) ≠ 0 := S₀.ne (Set.mem_singleton W) hg hi
  have hf0 : φ (rr j ι' O f) ≠ 0 := fun h => hfP ((S₀.ker f c hf).mp h)
  have hrep : Rep (φ.comp (rr j ι' O)) {W} _ f g := ⟨⟨c, hf, hg⟩, hg0, fun _ h => h ▸ hi, rfl⟩
  obtain ⟨l1, l2, l3, l4⟩ := loc_facts S₀ hf hfP hmin hg hi hrep.mem
  have hϖ' : ∀ W' : 𝒲, (C ϖ : MRing ι' O) ∈ W'.1 := fun W' =>
    (C_mem_comap j ι' W'.1).mp (by rw [W'.2.2.2]; exact hϖW)
  have hsp : ∀ W' : 𝒲, (specialIdeal W'.1).IsPrime := fun W' =>
    (special_mp hϖ W'.2.1 (hϖ' W')).isPrime
  have hα' : ∀ W' : 𝒲, φ (rr j ι' O f) / φ (rr j ι' O g) ∈ loc φ {W'.1} := fun W' =>
    loc_anti (Set.singleton_subset_iff.mpr W'.2) (hrep.proj hr hfib).mem
  have key := S.local_sum hr hWmp hPW hfib hy hanti l3
    (fun W' => FractionRing (MRing ι' (IsLocalRing.ResidueField O) ⧸ specialIdeal W'.1))
    (fun W' => (qm (specialIdeal W'.1)).comp (MvPolynomial.map (IsLocalRing.residue O)))
    (fun W' F => (qm_eq_zero _ _).trans (mem_special hϖ (hϖ' W') F)) _ hrep.mem
    (div_ne_zero hf0 hg0) hα'
  have hterm : ∀ W' : 𝒲, Ring.ord (loc φ {W'.1}) ⟨_, hα' W'⟩ =
      ((divCycle P' (rr j ι' O f) W'.1).toNat : ℕ∞) := fun W' =>
    (loc_facts (S.single W'.2) (hτ f c hf) hfP (hm _ W'.2) (hτ g c hg)
      (fun h => hi (by rw [← W'.2.2.2]; exact h)) (hα' W')).2.2.2
  have key2 : ∑ W' : 𝒲, ((divCycle P' (rr j ι' O f) W'.1).toNat : ℕ∞) * (srd j W'.1 : ℕ∞) =
      (((ffield (φ.comp (rr j ι' O))).relfinrank (ffield φ) : ℕ) : ℕ∞) *
        ((divCycle (P'.comap (rr j ι' O)) f W).toNat : ℕ∞) := by
    rw [← l4, ← key]
    refine Finset.sum_congr rfl fun W' _ => ?_
    rw [← hterm W', ← relDeg_eq W'.1]
    rfl
  have key3 : ∑ W' : 𝒲, (divCycle P' (rr j ι' O f) W'.1).toNat * srd j W'.1 =
      (ffield (φ.comp (rr j ι' O))).relfinrank (ffield φ) *
        (divCycle (P'.comap (rr j ι' O)) f W).toNat := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [Nat.cast_sum, Nat.cast_mul, ← key2]
    exact Finset.sum_congr rfl fun _ _ => Nat.cast_mul _ _
  have key4 := congrArg (Nat.cast : ℕ → ℤ) key3
  simp only [Nat.cast_sum, Nat.cast_mul, Int.toNat_of_nonneg (divCycle_nonneg _ _ _)] at key4
  rw [← key4, finsum_eq_sum_of_support_subset _ (s := 𝒲.toFinset),
    Finset.sum_set_coe 𝒲 (f := fun W' => divCycle P' (rr j ι' O f) W' * (srd j W' : ℤ))]
  · refine Finset.sum_congr rfl fun W' h => ?_
    rw [if_pos (Set.mem_toFinset.mp h).2.2]
  · intro W' h
    rw [Function.mem_support] at h
    rw [Set.coe_toFinset]
    split_ifs at h with h1
    · obtain ⟨a1, a2, a3, a4⟩ := divCycle_ne_zero_facts hP'.multiProj.multiHomog (hτ f c hf)
        (left_ne_zero_of_mul h)
      exact ⟨⟨a1, a4, a2⟩, a3, h1⟩
    · exact absurd rfl h
end PositivityTheory.Xgn.ModelPushforward
