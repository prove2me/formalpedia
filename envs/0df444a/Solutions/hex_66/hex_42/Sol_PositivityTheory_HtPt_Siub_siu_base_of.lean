-- Prove2me | solution 1 for PositivityTheory.HtPt.Siub.siu_base_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:48:55.826645+00:00
-- url     : https://prove2.me/submissions/150dcab7-612f-4f99-9d6f-264a926b6770

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_f5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionExists
import Definitions.hex_d5.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSubEqChartSecOver
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_ae.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RelDimMIdealOverEqTrdeg
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Definitions.hex_25.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeSegreLift
import Definitions.hex_a7.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubalgebraOfInvMem
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiubOf
import Theorems.hex_92.hex_7a.Thm_PositivityTheory_HtPt_Siub_exists_multilinear
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_54.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleCover_full_945502ec785a
import Theorems.hex_45.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechDSq_full_437ac901af23
import Theorems.hex_4d.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechExact_full_6ee6b2dec756
import Theorems.hex_03.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechFlat_full_f5359366b8c7
import Theorems.hex_09.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechTop_full_75657a2a4f88
import Theorems.hex_3b.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Cech_Cone_full_56baf9132ca4
import Theorems.hex_cb.hex_53.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Cech_Transport_full_8ee072dfb3ba
import Theorems.hex_8a.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CohomRetract_full_a56167f8cb0c
import Theorems.hex_11.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_DegLocExact_full_b36b4876bd47
import Theorems.hex_dd.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Extension_full_52d9815a3474
import Theorems.hex_49.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_FiniteTwists_full_f67204856a54
import Theorems.hex_88.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Generated_full_66a0c59350dd
import Theorems.hex_4a.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GradedPres_full_0fd9065d8ba3
import Theorems.hex_80.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GradedULift_full_dae52c78a166
import Theorems.hex_59.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPoint_full_b50d78012404
import Theorems.hex_62.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPositive_full_f8ebecc6ab06
import Theorems.hex_cc.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Exists_full_f07d7317aa94
import Theorems.hex_e8.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_full_2d08a7b7913c
import Theorems.hex_97.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_full_7d5ad5c67973
import Theorems.hex_f3.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Restrict_full_b59b266b141e
import Theorems.hex_09.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_full_51111f181853
import Theorems.hex_19.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_full_e201da9c231c
import Theorems.hex_56.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictTwist_full_ad7dbd48ad85
import Theorems.hex_41.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Restriction_full_ffa59dcc9cfa
import Theorems.hex_ab.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BundleOfDeg_full_327da50055ec
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_b0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_86581a543f69
import Theorems.hex_68.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreFinite_full_a4933d92485d
import Theorems.hex_3a.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreFree_full_f34c08175b00
import Theorems.hex_cb.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreOnto_full_3f22c3c0a089
import Theorems.hex_17.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerrePoly_LaurentCohom_full_b0b50ac30aeb
import Theorems.hex_ed.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerrePoly_Laurent_full_5941a26cc01a
import Theorems.hex_eb.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerrePoly_full_297947b217c2
import Theorems.hex_a9.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreTail_full_1543a7349458
import Theorems.hex_91.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreVanish_full_d69c4ac873bd
import Theorems.hex_63.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepData_JProper_full_32e60d3a8ea1
import Theorems.hex_9a.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_full_d5102e51a899
import Theorems.hex_08.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubvarDrop_full_ef296b41101e
import Theorems.hex_c7.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistFinite_full_693a6af3d8b3
import Theorems.hex_ad.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistSections_full_6836d3fbcd92
import Theorems.hex_3e.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleTwistGenerated_full_7971973fdc9c
import Theorems.hex_f9.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_pos_of_eventually_lower_cf01f4457600
import Theorems.hex_ff.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_full_5416d4f8697b
import Theorems.hex_56.hex_65.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_full_27b78af63e63
import Theorems.hex_a5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_full_3c31a3970a42
import Theorems.hex_fa.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_full_b510e8e83b66
import Theorems.hex_8a.hex_33.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_full_ee704963d4c9
import Theorems.hex_50.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_full_0c66abb922ae
import Theorems.hex_74.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_full_9be0f785df3c
import Theorems.hex_58.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_full_387bac3abff8
import Theorems.hex_cf.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_full_76382d88c543
import Theorems.hex_53.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_full_d76226a470e7
import Theorems.hex_4b.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_full_6946d5894041
import Theorems.hex_48.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_full_79815419df15
import Theorems.hex_01.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_full_d6a4a54ce7a1
import Theorems.hex_91.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_full_367751a6f20c
import Theorems.hex_a4.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveShift_full_223a2e4caf0f
import Theorems.hex_ee.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_full_1343954b1686
import Theorems.hex_b9.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_full_2b57b4d2e6f6
import Theorems.hex_36.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_full_d5706813b6b6
import Theorems.hex_6d.hex_91.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_full_22d79644875a
import Theorems.hex_e8.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_full_7918bed01704
import Theorems.hex_82.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_full_66d217133ee1
import Theorems.hex_23.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_full_d5874b23092e
import Theorems.hex_88.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_full_cc691bbcb599
import Theorems.hex_cf.hex_27.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_full_7edb3c42e515
import Theorems.hex_a6.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_full_691111804308
import Theorems.hex_98.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_full_f4fcd26110e0
import Theorems.hex_bb.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_full_2dc75e0b6f64
import Theorems.hex_6a.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_full_7b3fe873157e
import Theorems.hex_7e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_full_e4a37910a9db
import Theorems.hex_cb.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_full_168c8be204f7
import Theorems.hex_1c.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_full_2a840cdbfb6a
import Theorems.hex_61.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_full_f637d4f2f285
import Theorems.hex_ba.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_full_5c18f995faa6
import Theorems.hex_b6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_full_5651e788a99f
import Theorems.hex_61.hex_59.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_full_a6913b264424
import Theorems.hex_5b.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_full_79502d829842
import Theorems.hex_84.hex_39.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_full_2db4fff2cfec
import Theorems.hex_5b.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_full_9f97c7a61be3
import Theorems.hex_b3.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_full_84d682538147
import Theorems.hex_3b.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ShiftByUniformiser_full_80ad0f2a9b70
import Theorems.hex_ff.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_full_8fe07c1aa7fb
import Theorems.hex_db.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_full_e8abe55b867c
import Theorems.hex_d7.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_full_47011ebc762b
import Theorems.hex_0c.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_full_2811bc85ebb5
import Theorems.hex_36.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_full_77390cb64252
import Theorems.hex_d3.hex_94.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_full_bee9ac9009be
import Theorems.hex_96.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_full_07a10348de93
import Theorems.hex_e8.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_full_95b03c96e5cd
import Theorems.hex_82.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_full_d040b0af54bf
import Theorems.hex_b8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_full_dd96a1e44d7a
import Theorems.hex_8b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_full_e63a9be032be
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Siub
namespace PositivityTheory.HtPt.Siub
theorem _root_.solution (hnum : ∀ (M : Type) [AddCommGroup M] (d : ℕ) (f : MultilinearMap ℤ (fun _ : Fin (d + 1) => M) ℤ) (μ e : M), 0 < f (fun _ => μ) → ∃ t : ℚ, 0 < t ∧ ∀ (a : ℕ) (m : ℤ), 1 ≤ a → (m : ℚ) = a * t → ((d + 1 : ℕ) : ℤ) * f (Fin.snoc (α := fun _ => M) (fun _ : Fin d => a • μ + m • e) ((2 * m) • e)) < f (fun _ => a • μ + m • e)) :
    VeryAmpleNefPlusAmple.Statement → SectionCount.Statement → ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (d : ℕ) (μ : K → ℤ), IsModelWithBase F y k₀ → GroundTheory.Heights₂.Heights.FieldNumbers.relDim (mIdealOver F y) = ((d + 1 : ℕ) : WithBot (WithTop ℤ)) → IsNef F y μ → 0 < GroundTheory.Heights₂.Heights.NumbersDVR.intNum F (mIdealOver F y) (fun _ : Fin (d + 1) => μ) → ∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ ∃ σ ∈ secOver F y (a • μ - (m : ℤ) • baseDeg k₀), σ ≠ 0 := by
  intro hK hS F _ K _ _ ι _ Ω _ _ y k₀ d μ hy hd hnef hpos
  have hP := GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.isMultiProjPrime_mIdealOver (S := F) y hy.1
  obtain ⟨f, hf⟩ := exists_multilinear (M := K → ℤ) (n := d + 1)
    (fun v => GroundTheory.Heights₂.Heights.NumbersDVR.intNum F (mIdealOver F y) v)
    (GroundTheory.Heights₂.Heights.FieldNumbers.IntNumAdd.full F K ι (mIdealOver F y) hP.multiHomog hP.relevant
      (d + 1) hd)
  obtain ⟨t, ht, hlt⟩ := hnum (K → ℤ) d f μ (baseDeg k₀) (by rw [hf]; exact hpos)
  obtain ⟨a, m, ha, hm, hva⟩ := hK (d + 1) F K ι Ω y k₀ hy hd μ hnef t ht
  have hmpos : 0 < m := by
    have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    have : (0 : ℚ) < m := by rw [hm]; exact mul_pos ha' ht
    exact_mod_cast this
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hmpos.le
  have hr : 0 < r := by exact_mod_cast hmpos
  have hlt' := hlt a r ha hm
  rw [hf, hf] at hlt'
  have hq : (2 * (r : ℤ)) • baseDeg k₀ = (2 * r) • baseDeg k₀ := by
    rw [← natCast_zsmul]; push_cast; rfl
  rw [hq] at hlt'
  obtain ⟨C, hC⟩ := hS F K ι Ω y k₀ d (a • μ + (r : ℤ) • baseDeg k₀) (2 * r) hy hd hva (by omega)
  obtain ⟨n, hn, hfin⟩ := GroundTheory.Heights₂.Heights.Kleiman.exists_pos_of_eventually_lower (d := d)
    (sub_pos.mpr hlt') (C := C)
    (f := fun n : ℕ => (Module.finrank F
      (secOver F y (n • (a • μ + (r : ℤ) • baseDeg k₀ - (2 * r) • baseDeg k₀))) : ℝ))
    (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
      have := hC n hn
      rwa [Int.cast_sub, Int.cast_mul, Int.cast_natCast]⟩) 1 one_pos
  rw [one_mul] at hfin
  have e : n • (a • μ + (r : ℤ) • baseDeg k₀ - (2 * r) • baseDeg k₀) =
      (n * a) • μ - ((n * r : ℕ) : ℤ) • baseDeg k₀ := by
    module
  rw [e] at hfin
  refine ⟨n * a, n * r, Nat.mul_pos hn ha, Nat.mul_pos hn hr, ?_⟩
  refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
  rw [h, finrank_bot] at hfin
  simp at hfin
end PositivityTheory.HtPt.Siub
