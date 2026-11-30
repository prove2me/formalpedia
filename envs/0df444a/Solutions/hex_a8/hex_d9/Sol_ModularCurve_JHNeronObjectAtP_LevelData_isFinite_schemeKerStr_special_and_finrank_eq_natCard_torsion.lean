-- Prove2me | solution 1 for ModularCurve.JHNeronObjectAtP.LevelData.isFinite_schemeKerStr_special_and_finrank_eq_natCard_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:09.976215+00:00
-- url     : https://prove2.me/submissions/a0630ab8-e723-5614-becb-998318d9064e

import Mathlib
import Definitions.hex_32.hex_c9.Def_ModularCurve_JHNeronObjectAtP
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Theorems.hex_8d.hex_4b.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul
import Theorems.hex_69.hex_a0.Thm_GoodReductionJacobian_RelativeGroupLaw_isCommutative_of_abelianSchemePropertyBundle
import Theorems.hex_4b.hex_c5.Thm_GaloisRep_isDiscreteValuationRing_ratLocalizedAt
import Theorems.hex_b8.hex_cc.Thm_AlgebraicGeometry_natCard_sections_eq_finrank_specialFibre_of_flat_of_isReduced
import Theorems.hex_17.hex_50.Thm_ValuationSubring_henselianLocalRing_of_isAlgClosed
import Theorems.hex_1d.hex_75.Thm_GoodReductionJacobian_RelativeGroupLaw_isReduced_pullback_schemeKerStr_residueField_of_isUnit
import Theorems.hex_a0.hex_62.Thm_AlgebraicGeometry_exists_section_comp_eq_iff_factors_of_universallyClosed_of_valuationRing
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_ModularCurve_JHNeronObjectAtP_LevelData_isFinite_schemeKerStr_special_and_finrank_eq_natCard_torsion
p2m_attr_erase "instance" "GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ"
p2m_attr_erase "instance" "PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_δ_gS PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraValFG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram"
p2m_attr_erase "instance" "AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraValFG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.kw_ffgc_finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring_definitions AlgebraicCurve.Place.kw_ffgc_isScalarTower_integersIntegersCompletion ModularCurve.KwF4gRRTate.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.kw_ffgc_continuousSMul_adicCompletionComap AlgebraicCurve.Place.kw_ffgc_isScalarTower_integersCompletionCompletion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers_definitions IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers_definitions IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers_definitions IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_definitions IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_definitions AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.KwNo6Pin.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx"
p2m_attr_erase "instance" "AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltd_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltd_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.acg ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup"
p2m_attr_erase "instance" "ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections"
p2m_attr_erase "instance" "AlgebraicGeometry.ProjSpace.twistFam.addCommGroup kmfloorsGlue_int_three_isPrime kmfloorsGlue_int_bot_isPrime"
p2m_attr_erase "simp" "AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj"
p2m_attr_erase "simp" "AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe"
p2m_attr_erase "simp" "AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.designationOfRepresentableBy_P AlgebraicGeometry.RelPicard.designationOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint"
p2m_attr_erase "simp" "AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd"
p2m_attr_erase "simp" "AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sres_sresTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sres_sres AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.kw_ffgc_adicCompletionComapIntegers_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.Lg37.Lg37CompletionSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq"
p2m_attr_erase "simp" "ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq"
p2m_attr_erase "simp" "AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LFP.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc"
p2m_attr_erase "simp" "AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_tma AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec"

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian ModularCurve IsLocalRing AlgebraicCurve~genus ModularCurve.JZeroNeronObjectAtP ModularCurve.JHNeronObjectAtP"

namespace ABOrderCb9ec1cc

universe u

variable {R : Type u} [CommRing R]

theorem nsmul_coe {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ)
    (x : SchemeHomOver t f) : (G.nsmul t n x).1 = x.1 ≫ G.schemeNsmul n := by
  have h := G.nsmul_natural f t x.1 x.2 n RelativeGroupLaw.idPoint
  have hx : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) = x :=
    Subtype.ext (Category.comp_id _)
  rw [hx] at h
  rw [← h]
  rfl

theorem baseChangePointToBase_nsmul {R' : Type u} [CommRing R']
    (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R')) (n : ℕ)
    (x : SchemeHomOver t' (RelativeGroupLaw.baseChangeStr ι f)) :
    RelativeGroupLaw.baseChangePointToBase ι ((G.baseChange ι).nsmul t' n x) =
      G.nsmul _ n (RelativeGroupLaw.baseChangePointToBase ι x) := by
  induction n with
  | zero => exact RelativeGroupLaw.baseChangePointToBase_one ι G t'
  | succ n ih =>
      rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.baseChangePointToBase_mul, ih]

theorem schemeNsmul_baseChange_fst {R' : Type u} [CommRing R']
    (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) (n : ℕ) :
    (G.baseChange ι).schemeNsmul n ≫ pullback.fst f ι = pullback.fst f ι ≫ G.schemeNsmul n := by
  have h := congrArg Subtype.val (baseChangePointToBase_nsmul ι G (RelativeGroupLaw.baseChangeStr ι f) n
    RelativeGroupLaw.idPoint)
  rw [RelativeGroupLaw.baseChangePointToBase_coe, nsmul_coe, nsmul_coe, RelativeGroupLaw.baseChangePointToBase_coe] at h
  simpa using h

theorem fst_comp_eq_schemeKerStr {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (n : ℕ) :
    pullback.fst (G.schemeNsmul n) (G.one (𝟙 _)).1 ≫ f = G.schemeKerStr n := by
  calc pullback.fst (G.schemeNsmul n) (G.one (𝟙 _)).1 ≫ f
      = pullback.fst (G.schemeNsmul n) (G.one (𝟙 _)).1 ≫ G.schemeNsmul n ≫ f := by rw [G.schemeNsmul_over]
    _ = (pullback.snd (G.schemeNsmul n) (G.one (𝟙 _)).1 ≫ (G.one (𝟙 _)).1) ≫ f := by
          rw [← Category.assoc, pullback.condition]
    _ = G.schemeKerStr n := by rw [Category.assoc, (G.one (𝟙 _)).2, Category.comp_id]

theorem exists_isPullback_schemeKerStr_baseChange₀ {R' : Type u} [CommRing R']
    (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) (n : ℕ) :
    ∃ π : (G.baseChange ι).schemeKer n ⟶ G.schemeKer n,
      IsPullback π ((G.baseChange ι).schemeKerStr n) (G.schemeKerStr n) ι := by
  set L₂ := G.baseChange ι with hL₂
  let c := pullback.fst f ι
  let q₂ := pullback.snd f ι
  have hc : IsPullback c q₂ f ι := IsPullback.of_hasPullback f ι
  set N₁ := G.schemeNsmul n with hN₁
  set N₂ := L₂.schemeNsmul n with hN₂
  have hcN : N₂ ≫ c = c ≫ N₁ := schemeNsmul_baseChange_fst ι G n
  have hN₂q : N₂ ≫ q₂ = q₂ := L₂.schemeNsmul_over n
  set e₁ := (G.one (𝟙 _)).1 with he₁
  set e₂ := (L₂.one (𝟙 _)).1 with he₂
  have he₁q : e₁ ≫ f = 𝟙 _ := (G.one (𝟙 _)).2
  have he₂q : e₂ ≫ q₂ = 𝟙 _ := (L₂.one (𝟙 _)).2
  have he₂p : e₂ ≫ c = (G.one (𝟙 _ ≫ ι)).1 :=
    congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_one ι G (𝟙 _))
  have he : e₂ ≫ c = ι ≫ e₁ := by
    rw [he₂p]
    exact (congrArg Subtype.val (G.one_natural (𝟙 _) (𝟙 _ ≫ ι) ι (by simp))).symm
  have he_sq : IsPullback e₂ ι c e₁ := by
    refine IsPullback.of_right ?_ he hc.flip
    rw [he₂q, he₁q]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  let a₁ := pullback.fst N₁ e₁
  let b₁ := pullback.snd N₁ e₁
  let a₂ := pullback.fst N₂ e₂
  let b₂ := pullback.snd N₂ e₂
  let π : pullback N₂ e₂ ⟶ pullback N₁ e₁ := pullback.lift (a₂ ≫ c) (b₂ ≫ ι) (by
    rw [Category.assoc, ← hcN, ← Category.assoc, pullback.condition, Category.assoc, he, Category.assoc])
  have hπ₁ : π ≫ a₁ = a₂ ≫ c := pullback.lift_fst _ _ _
  have hπ₂ : π ≫ b₁ = b₂ ≫ ι := pullback.lift_snd _ _ _
  have sK₁ : IsPullback b₁ a₁ e₁ N₁ := (IsPullback.of_hasPullback N₁ e₁).flip
  have sK₂ : IsPullback b₂ a₂ e₂ N₂ := (IsPullback.of_hasPullback N₂ e₂).flip
  have BIG : IsPullback (b₂ ≫ ι) a₂ e₁ (N₂ ≫ c) := sK₂.paste_horiz he_sq.flip
  have TOP : IsPullback π a₂ a₁ c := by
    refine IsPullback.of_right ?_ hπ₁ sK₁
    rw [hπ₂, ← hcN]
    exact BIG
  have ALL : IsPullback π (a₂ ≫ q₂) (a₁ ≫ f) ι := TOP.paste_vert hc
  refine ⟨π, ?_⟩
  have h₁ : a₁ ≫ f = G.schemeKerStr n := fst_comp_eq_schemeKerStr G n
  have h₂ : a₂ ≫ q₂ = L₂.schemeKerStr n := fst_comp_eq_schemeKerStr L₂ n
  rw [h₁, h₂] at ALL
  exact ALL

theorem exists_isPullback_schemeKerStr_baseChange {R' R'' : Type u} [CommRing R'] [CommRing R'']
    (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    (ι' : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R'))
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) (n : ℕ) :
    ∃ π : (G.baseChange (ι' ≫ ι)).schemeKer n ⟶ (G.baseChange ι).schemeKer n,
      IsPullback π ((G.baseChange (ι' ≫ ι)).schemeKerStr n) ((G.baseChange ι).schemeKerStr n) ι' := by
  obtain ⟨π₁, h₁⟩ := exists_isPullback_schemeKerStr_baseChange₀ ι G n
  obtain ⟨π₂, h₂⟩ := exists_isPullback_schemeKerStr_baseChange₀ (ι' ≫ ι) G n
  refine ⟨h₁.lift π₂ ((G.baseChange (ι' ≫ ι)).schemeKerStr n ≫ ι') (by rw [Category.assoc]; exact h₂.w), ?_⟩
  exact IsPullback.of_right (by rw [h₁.lift_fst]; exact h₂) (h₁.lift_snd _ _ _) h₁

end ABOrderCb9ec1cc

open ABOrderCb9ec1cc in
set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 3200000 in

theorem solution
    (p M : ℕ) [Fact p.Prime] [NeZero M] (H : Subgroup (ZMod M)ˣ) (hpM : p ∣ M)
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (Λ : JHNeronObjectAtP.LevelData p M H hpM A)
    (hΛ : GoodReductionJacobian.AbelianSchemePropertyBundle (baseRing p) Λ.f)
    (hΛpts_add : ∀ x y : JH (M / p) (infSubgroup p M H hpM), Λ.pts (x + y) = Λ.L.mul _ (Λ.pts x) (Λ.pts y))
    (m : ℕ) (hm : 0 < m) :
    IsFinite ((Λ.L.baseChange (resPt A ≫ Λ.σA)).schemeKerStr m) ∧
    (letI := Scheme.TwoAffineOpenCover.algebraOfHom ((Λ.L.baseChange (resPt A ≫ Λ.σA)).schemeKerStr m) ⊤
     Module.finrank (ResidueField ↥A) Γ((Λ.L.baseChange (resPt A ≫ Λ.σA)).schemeKer m, ⊤) =
       Nat.card ↥(Pic0.torsion (AlgebraicClosure ℚ) (xHFunctionFieldBar (M / p) (infSubgroup p M H hpM)) m)) := by
  classical
  have hp : p.Prime := Fact.out

  haveI hdvr : IsDiscreteValuationRing (baseRing p) := GaloisRep.isDiscreteValuationRing_ratLocalizedAt p hp

  have hΛc : Λ.L.IsCommutative :=
    GoodReductionJacobian.RelativeGroupLaw.isCommutative_of_abelianSchemePropertyBundle hΛ Λ.L
  have hcomm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (baseRing p))) (x y : SchemeHomOver t Λ.f),
      Λ.L.mul t x y = Λ.L.mul t y x := fun t x y => hΛc t x y
  haveI : IsSeparated Λ.f := by haveI := hΛ.proper; infer_instance
  haveI : IsProper Λ.f := hΛ.proper

  obtain ⟨hfinm, hflatm⟩ := GoodReductionJacobian.RelativeGroupLaw.isFinite_and_flat_schemeNsmul Λ.L hΛ
    (fun t x y => hcomm t x y) m hm
  haveI : IsFinite (Λ.L.schemeNsmul m) := hfinm
  haveI : Flat (Λ.L.schemeNsmul m) := hflatm

  haveI : IsFinite (Λ.L.schemeKerStr m) := by
    show IsFinite (pullback.snd (Λ.L.schemeNsmul m) (Λ.L.one (𝟙 _)).1); infer_instance
  haveI : Flat (Λ.L.schemeKerStr m) := by
    show Flat (pullback.snd (Λ.L.schemeNsmul m) (Λ.L.one (𝟙 _)).1); infer_instance
  set LA := Λ.L.baseChange Λ.σA with hLA
  obtain ⟨πA, hπA⟩ := exists_isPullback_schemeKerStr_baseChange₀ Λ.σA Λ.L m
  haveI hfinA : IsFinite (LA.schemeKerStr m) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hπA inferInstance
  haveI hflatA : Flat (LA.schemeKerStr m) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hπA inferInstance
  haveI : IsAffineHom (LA.schemeKerStr m) := inferInstance
  haveI : IsSeparated (LA.schemeKerStr m) := inferInstance

  obtain ⟨πs, hπs⟩ := exists_isPullback_schemeKerStr_baseChange Λ.σA (resPt A) Λ.L m
  let ιK : Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ Spec (CommRingCat.of ↥A) :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥A (AlgebraicClosure ℚ)))
  set LK := Λ.L.baseChange (ιK ≫ Λ.σA) with hLK
  obtain ⟨πK, hπK⟩ := exists_isPullback_schemeKerStr_baseChange Λ.σA ιK Λ.L m

  have hcommK : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (AlgebraicClosure ℚ)))
      (x y : SchemeHomOver t (RelativeGroupLaw.baseChangeStr (ιK ≫ Λ.σA) Λ.f)), LK.mul t x y = LK.mul t y x :=
    fun t x y => (RelativeGroupLaw.IsCommutative.baseChange (ιK ≫ Λ.σA) (fun t x y => hcomm t x y)) t x y
  have hunitK : IsUnit ((m : ℕ) : AlgebraicClosure ℚ) := (Nat.cast_ne_zero.2 hm.ne').isUnit
  haveI hredK : IsReduced (LK.schemeKer m) := by
    have h := GoodReductionJacobian.RelativeGroupLaw.isReduced_pullback_schemeKerStr_residueField_of_isUnit
      LK hcommK m hunitK
    have hbij : Function.Bijective (algebraMap (AlgebraicClosure ℚ) (IsLocalRing.ResidueField (AlgebraicClosure ℚ))) :=
      ⟨(algebraMap (AlgebraicClosure ℚ) (IsLocalRing.ResidueField (AlgebraicClosure ℚ))).injective,
        IsLocalRing.residue_surjective⟩
    haveI : IsIso (CommRingCat.ofHom (algebraMap (AlgebraicClosure ℚ) (IsLocalRing.ResidueField (AlgebraicClosure ℚ)))) :=
      (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
    exact isReduced_of_isOpenImmersion (inv (pullback.fst (LK.schemeKerStr m)
      (Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure ℚ) (IsLocalRing.ResidueField (AlgebraicClosure ℚ)))))))

  haveI : HenselianLocalRing ↥A := ValuationSubring.henselianLocalRing_of_isAlgClosed A
  obtain ⟨-, hcount⟩ :=
    AlgebraicGeometry.natCard_sections_eq_finrank_specialFibre_of_flat_of_isReduced (AlgebraicClosure ℚ)
      (LA.schemeKerStr m) ((Λ.L.baseChange (resPt A ≫ Λ.σA)).schemeKerStr m) πs hπs (LK.schemeKerStr m) πK hπK
  refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hπs hfinA, ?_⟩
  rw [← hcount]

  let SA : Scheme.{0} := Spec (CommRingCat.of ↥A)
  let Tz := {z : SchemeHomOver (𝟙 SA) (RelativeGroupLaw.baseChangeStr Λ.σA Λ.f) // LA.IsTorsionPoint (𝟙 SA) m z}
  have hfst : pullback.fst (LA.schemeNsmul m) (LA.one (𝟙 SA)).1 ≫ RelativeGroupLaw.baseChangeStr Λ.σA Λ.f =
      pullback.snd (LA.schemeNsmul m) (LA.one (𝟙 SA)).1 := fst_comp_eq_schemeKerStr LA m

  let e1 : {s : SA ⟶ LA.schemeKer m // s ≫ LA.schemeKerStr m = 𝟙 _} ≃ Tz :=
    { toFun := fun s => ⟨⟨s.1 ≫ pullback.fst _ _, by rw [Category.assoc, hfst]; exact s.2⟩, by
        apply Subtype.ext
        rw [nsmul_coe]
        show (s.1 ≫ pullback.fst _ _) ≫ LA.schemeNsmul m = (LA.one (𝟙 SA)).1
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        have := s.2
        rw [this, Category.id_comp]⟩
      invFun := fun z => ⟨pullback.lift z.1.1 (𝟙 _) (by
          have h := congrArg Subtype.val z.2
          rw [nsmul_coe] at h
          rw [h, Category.id_comp]), pullback.lift_snd _ _ _⟩
      left_inv := fun s => by
        apply Subtype.ext
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
        · rw [pullback.lift_snd]; exact s.2.symm
      right_inv := fun z => Subtype.ext (Subtype.ext (pullback.lift_fst _ _ _)) }

  let Ty := {y : SchemeHomOver (𝟙 SA ≫ Λ.σA) Λ.f // Λ.L.IsTorsionPoint _ m y}
  let e2 : Tz ≃ Ty := (RelativeGroupLaw.baseChangePointEquiv Λ.σA (𝟙 SA)).subtypeEquiv (fun z => by
    show LA.nsmul _ m z = LA.one _ ↔ Λ.L.nsmul _ m (RelativeGroupLaw.baseChangePointToBase Λ.σA z) = Λ.L.one _
    rw [← baseChangePointToBase_nsmul, ← RelativeGroupLaw.baseChangePointToBase_one Λ.σA Λ.L (𝟙 SA)]
    exact ⟨fun h => by rw [h], fun h => (RelativeGroupLaw.baseChangePointEquiv Λ.σA (𝟙 SA)).injective h⟩)

  have hbar : barPt A ≫ (𝟙 SA ≫ Λ.σA) = genPt p := by rw [Category.id_comp]; exact Λ.hσA
  let res : SchemeHomOver (𝟙 SA ≫ Λ.σA) Λ.f → SchemeHomOver (genPt p) Λ.f :=
    GoodReductionJacobian.schemeHomOverComp (barPt A) hbar
  have hker : RingHom.ker (A.subtype) ≤ nilradical ↥A := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (A.subtype_injective)]
    exact bot_le
  haveI hdom : IsDominant (barPt A) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr hker⟩
  have res_inj : ∀ y y' : SchemeHomOver (𝟙 SA ≫ Λ.σA) Λ.f, res y = res y' → y = y' := by
    intro y y' h
    apply Subtype.ext
    exact ext_of_isDominant_of_isSeparated Λ.f (y.2.trans y'.2.symm) (barPt A) (congrArg Subtype.val h)
  have res_nsmul : ∀ (n : ℕ) (y : SchemeHomOver (𝟙 SA ≫ Λ.σA) Λ.f), res (Λ.L.nsmul _ n y) = Λ.L.nsmul _ n (res y) :=
    fun n y => Λ.L.nsmul_natural _ _ (barPt A) hbar n y
  have res_one : res (Λ.L.one _) = Λ.L.one _ := Λ.L.one_natural _ _ (barPt A) hbar
  have pts_zero : Λ.pts 0 = Λ.L.one (genPt p) := by
    letI := Λ.L.pointGroup (genPt p)
    have h : Λ.pts 0 * Λ.pts 0 = Λ.pts 0 := by
      have := hΛpts_add 0 0
      rw [add_zero] at this
      exact this.symm
    exact mul_eq_left.mp h
  have pts_nsmul : ∀ (n : ℕ) (x : ModularCurve.JH (M / p) (ModularCurve.infSubgroup p M H hpM)),
      Λ.pts (n • x) = Λ.L.nsmul (genPt p) n (Λ.pts x) := by
    intro n x
    induction n with
    | zero => rw [zero_nsmul, RelativeGroupLaw.nsmul_zero]; exact pts_zero
    | succ n ih => rw [succ_nsmul, hΛpts_add, ih, RelativeGroupLaw.nsmul_succ]

  let F := ↥(Pic0.torsion (AlgebraicClosure ℚ) (ModularCurve.xHFunctionFieldBar (M / p) (ModularCurve.infSubgroup p M H hpM)) m)
  have mem_tors : ∀ x : ModularCurve.JH (M / p) (ModularCurve.infSubgroup p M H hpM),
      x ∈ Pic0.torsion (AlgebraicClosure ℚ) (ModularCurve.xHFunctionFieldBar (M / p) (ModularCurve.infSubgroup p M H hpM)) m ↔
        m • x = 0 := by
    intro x
    rw [Pic0.mem_torsion, natCast_zsmul]
  let φ : Ty → F := fun y => ⟨Λ.pts.symm (res y.1), by
    refine (mem_tors _).2 ?_
    apply Λ.pts.injective
    rw [pts_nsmul, Equiv.apply_symm_apply, ← res_nsmul, y.2, res_one, pts_zero]⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro y y' h
      have h1 : Λ.pts.symm (res y.1) = Λ.pts.symm (res y'.1) := congrArg Subtype.val h
      exact Subtype.ext (res_inj _ _ (Λ.pts.symm.injective h1))
    · intro x

      have hx : m • (x : ModularCurve.JH (M / p) (ModularCurve.infSubgroup p M H hpM)) = 0 := (mem_tors _).1 x.2
      let yK : SchemeHomOver (barPt A ≫ Λ.σA) Λ.f := ⟨(Λ.pts x.1).1, by rw [(Λ.pts x.1).2, Λ.hσA]⟩
      let zK : SchemeHomOver (barPt A) (RelativeGroupLaw.baseChangeStr Λ.σA Λ.f) :=
        RelativeGroupLaw.baseChangePointOfBase Λ.σA yK
      have hyK : Λ.L.IsTorsionPoint _ m yK := by
        have h1 : Λ.L.nsmul (genPt p) m (Λ.pts x.1) = Λ.L.one (genPt p) := by
          rw [← pts_nsmul, hx, pts_zero]
        have key : ∀ (t : Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ base p) (ht : t = genPt p)
            (y : SchemeHomOver t Λ.f), y.1 = (Λ.pts x.1).1 → Λ.L.IsTorsionPoint t m y := by
          rintro t rfl y hy
          have : y = Λ.pts x.1 := Subtype.ext hy
          subst this
          exact h1
        exact key _ Λ.hσA yK rfl
      have hzK : LA.IsTorsionPoint _ m zK := by
        apply (RelativeGroupLaw.baseChangePointEquiv Λ.σA (barPt A)).injective
        show RelativeGroupLaw.baseChangePointToBase Λ.σA (LA.nsmul _ m zK) =
          RelativeGroupLaw.baseChangePointToBase Λ.σA (LA.one _)
        rw [baseChangePointToBase_nsmul, RelativeGroupLaw.baseChangePointToBase_one,
          RelativeGroupLaw.baseChangePointToBase_ofBase]
        exact hyK
      let xbar : Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ LA.schemeKer m :=
        pullback.lift zK.1 (barPt A) (by
          have h := congrArg Subtype.val hzK
          rw [nsmul_coe] at h
          rw [h]
          exact (congrArg Subtype.val (LA.one_natural (𝟙 SA) (barPt A) (barPt A) (Category.comp_id _))).symm)
      have hxbar : xbar ≫ LA.schemeKerStr m = Spec.map (CommRingCat.ofHom (algebraMap ↥A (AlgebraicClosure ℚ))) :=
        pullback.lift_snd _ _ _

      obtain ⟨s, hs, hsx⟩ :=
        (AlgebraicGeometry.exists_section_comp_eq_iff_factors_of_universallyClosed_of_valuationRing ↥A
          (AlgebraicClosure ℚ) (LA.schemeKerStr m) (𝟙 _) (Scheme.emptyTo _)
          (Set.eq_univ_of_forall fun y => Or.inl ⟨y, by simp⟩)
          (by rintro ⟨y, -⟩; exact PEmpty.elim y) xbar (by rw [hxbar])).mpr ⟨xbar, Category.comp_id _⟩
      refine ⟨e2 (e1 ⟨s, hs⟩), ?_⟩
      apply Subtype.ext
      show Λ.pts.symm (res (e2 (e1 ⟨s, hs⟩)).1) = x.1
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      show barPt A ≫ (s ≫ pullback.fst _ _) ≫ pullback.fst Λ.f Λ.σA = (Λ.pts x.1).1
      have hb : barPt A = Spec.map (CommRingCat.ofHom (algebraMap ↥A (AlgebraicClosure ℚ))) := rfl
      have hx1 : xbar ≫ pullback.fst _ _ = zK.1 := pullback.lift_fst _ _ _
      have hz1 : zK.1 ≫ pullback.fst Λ.f Λ.σA = (Λ.pts x.1).1 := by
        rw [RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]
      rw [hb, ← Category.assoc, ← Category.assoc, hsx, hx1, hz1]
  rw [Nat.card_congr e1, Nat.card_congr e2, Nat.card_congr (Equiv.ofBijective φ hφ)]

end S_ModularCurve_JHNeronObjectAtP_LevelData_isFinite_schemeKerStr_special_and_finrank_eq_natCard_torsion
end P2MW
export P2MW.S_ModularCurve_JHNeronObjectAtP_LevelData_isFinite_schemeKerStr_special_and_finrank_eq_natCard_torsion (solution)
