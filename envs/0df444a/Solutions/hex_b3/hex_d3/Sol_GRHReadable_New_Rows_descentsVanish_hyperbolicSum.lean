-- Prove2me | solution 1 for GRHReadable.New.Rows.descentsVanish_hyperbolicSum
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:09:06.711163+00:00
-- url     : https://prove2.me/submissions/26147263-d484-4be7-a52a-1185830b2558

import Mathlib
import Definitions.hex_51.hex_f7.Def_GRHReadableT161
import Definitions.hex_cd.hex_a7.Def_GRHReadableT166
import Theorems.hex_c7.hex_63.Thm_GRHReadable_New_DescentPair_descentsVanish_of_hyperplaneSumsAnnihilate

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Transference, first minima and short bases of lattices of hermitian spaces

Minkowski's bound and weak transference in a Euclidean space `E` of dimension `m` give short vectors
and a covering radius for a subgroup `Λ` whose dual has no nonzero vectors shorter than `ρ > 0`. For
a hermitian space `V` with a point, the lattice of `V` defines a first minimum, cut off at `1`, and
a height on the adelic unitary group, against which growth and decay are measured.

## Main definitions and results

* `New.weak_transference`: if `m ≥ 1`, `Λ` has a nonzero vector shorter than `2 m / ρ`.
* `New.weak_transference_covering_radius`: every vector is within `m ^ 2 / ρ` of `Λ`.
* `New.Space.archCoords`, `New.Space.firstMinimum`, `New.Space.height`: the archimedean coordinates
  of a rational vector, the first minimum of the lattice cut off at `1`, and the inverse of the
  first minimum of the moved space `V.move g`, the height at `g`.
* `New.Space.IsModerate`, `New.Space.IsRapid`: moderate growth and rapid decay against the height.
* `New.Space.form_eq_zero_of_norm_mul_lt_one`, `New.Space.firstMinimum_move_eq_one`,
  `New.Space.firstMinimum_pos`: lattice vectors whose lengths have product below `1` are orthogonal;
  the minimum is `1` in a definite space, and positive in any space as the lattice is discrete. The
  comparison of heights on `Γ g Ξ` for compact `Ξ` is `New.Space.exists_height_le_mul` in
  `Lib.Adelic.AutomorphicForms.Basic`.
* `New.Space.exists_short_basis`: the lattice contains a basis of vectors of length at most a
  constant over the first minimum.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over a CM field E (class
  `CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite
  places; `V.move g` is (J, xg).
* `New.G`: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space.vecAtPoint`: for a space (J, x), the adelic coordinates x⁻¹y of a vector y in E^n.
* `New.Space.baseLattice`: for a space (J, x), the lattice E^n ∩ x_f Ô^n, as an additive subgroup of
  E^n.
* `New.Space.sum`: for spaces V, W with signs s, t, the space with concatenated signs whose matrix
  and point are the block diagonal sums of those of V and W.

## Relation to the literature

Known result: Transference theorem for the covering radius of a lattice against its dual's first
minimum. The constant here is m squared in dimension m, where the sharp forms have a constant linear
in m. The result holds for any subgroup of a Euclidean space whose dual has no short nonzero vector,
and is proved by projecting along a short vector. Source: Lagarias-Lenstra-Schnorr, Korkin-Zolotarev
bases and successive minima of a lattice and its reciprocal lattice, Combinatorica 10 (1990); sharp
forms in Banaszczyk, Math. Ann. 296 (1993), and Miller-Stephens-Davidowitz, Kissing numbers and
transference theorems from generalized tail bounds, SIAM J. Discrete Math. 33 (2019).

See also `Lib.Adelic.AutomorphicForms.Cuspidality` and `Lib.Adelic.Reduction.FiniteVolume`.
-/

noncomputable section

/-!
## Weak transference: Minkowski's bound and the covering radius

Geometry of numbers in a Euclidean space `E` of dimension `m`, for a subgroup `Λ` whose dual has no
nonzero vectors shorter than `ρ > 0`. This hypothesis forces `Λ` to span `E`, but `Λ` need not be
discrete.
-/

/-!
## Dilations, first minimum, height, moderate and rapid functions

* `New.dilationGroup`: pairs `(g, c)` of a unitary matrix `g` and a unit `c` such that `g` scales
  the columns of a matrix `A` by `c` and satisfies `wᴴ J (g v) = wᴴ J v` for `v`, `w` orthogonal to
  `A`, that is, acts trivially on the orthogonal complement modulo its radical.
-/

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`New.Space`) with point `x` gives a lattice `New.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`New.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`New.Space.vecAtPoint`) respectively.

* `New.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`New.Space.isIntegral_form`) that
  is small at every infinite place (`New.Space.norm_form_le_norm_archCoords_mul`).
-/

section FirstMinimum

open _root_.EuclideanSpace _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Prod

namespace New.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

/-- For a rational isometry `γ` of `V` and `g` in `G`, the coordinates of `γ y` at `γ g` are the
coordinates of `y` at `g`. Here `γ` enters `G` as x⁻¹γx, with x the point of `V`
(`New.Space.ratEmbed`), and the coordinates at `g` are those in the moved space `V.move g`. -/
lemma move_ratEmbed_mul_vecAtPoint_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y) =
      (V.move g).vecAtPoint y :=
  calc (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y)
    _ = (V.ratEmbed γ * g)⁻¹.adeleMatrix *ᵥ (V.ratEmbed γ).adeleMatrix *ᵥ V.vecAtPoint y := by
      rw [vecAtPoint_move, ratEmbed_mulVec_vecAtPoint]
    _ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint y := by
      rw [mulVec_mulVec, ← G.adeleMatrix_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    _ = (V.move g).vecAtPoint y := (vecAtPoint_move g y).symm

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), and `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), we have L_{γg} = γ L_g. Here L_g = E^n ∩ x_f g_f Ô^n is the base lattice of the moved space
`V.move g`, and `γ` enters `G E s` as x⁻¹γx (`New.Space.ratEmbed`). -/
lemma baseLattice_move_ratEmbed_mul (γ : U V.J) (g : G E s) :
    ((V.move (V.ratEmbed γ * g)).baseLattice : Set (n → E)) =
      (fun y : n → E ↦ (γ : Matrix n n E) *ᵥ y) '' (V.move g).baseLattice := by
  -- Membership of `γ y` on the left and of `y` on the right read the same coordinates.
  have h_mem_iff (y : n → E) :
      (γ : Matrix n n E) *ᵥ y ∈ (V.move (V.ratEmbed γ * g)).baseLattice ↔
        y ∈ (V.move g).baseLattice := by
    simp [baseLattice, move_ratEmbed_mul_vecAtPoint_mulVec]
  ext z
  refine ⟨fun hz ↦ ⟨((γ⁻¹ : U V.J) : Matrix n n E) *ᵥ z, ?_, by simp [mulVec_mulVec]⟩, ?_⟩
  · exact (h_mem_iff _).1 (by simpa [mulVec_mulVec] using hz)
  · rintro ⟨y, hy, rfl⟩
    exact (h_mem_iff y).2 hy

/-- For a space `V` = (J, x), a rational isometry `γ` of J (an element of `U V.J`), `g` in the
adelic unitary group `G E s` of the standard form (diag(s) at the infinite places, 1 at the finite
places), and `y` in E^n, we have ‖γy‖_{γg} = ‖y‖_g. Here ‖y‖_g is the norm of the archimedean
coordinates of `y` in the moved space `V.move g`, and `γ` enters `G E s` as x⁻¹γx
(`New.Space.ratEmbed`), since x carries the form J to the standard one. -/
lemma norm_archCoords_move_ratEmbed_mul_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    ‖(V.move (V.ratEmbed γ * g)).archCoords ((γ : Matrix n n E) *ᵥ y)‖ =
      ‖(V.move g).archCoords y‖ := by
  simp [archCoords, move_ratEmbed_mul_vecAtPoint_mulVec]

/-! ### The first minimum and comparison of lengths -/

/-! ### Lower bounds for the first minimum -/

end New.Space

end FirstMinimum

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum. For a nonzero `d` in the different, the dual of `2 d⁻¹ L` has no
nonzero vector shorter than the first minimum, as `L` is unimodular. So transference applies to
`2 d⁻¹ L`.
-/

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.IsotropicSplitting
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hyperbolic space and splittings of a hermitian space along isotropic subspaces

A hermitian space `V : New.Space E n s` has Gram matrix `V.J` over `E` and an adelic frame `V.x`
taking it to `New.stdForm E s`. `New.G E s` is the adelic unitary group of that form, and `V.Γ` is
its group of rational points. Here `E` is a CM field (`CMType E`), and `WeilData E` supplies the
purely imaginary `j` (`star j = -j`) used below. The file constructs hyperbolic space together with
its frame, and defines adelic matrices that are orthonormal at the infinite places and integral at
the finite ones. It then studies a splitting, or Witt decomposition,
`V = (range l ⊕ range k) ⊥ i V₀` with `l` and `k` isotropic and dual: it gives the frames and
coordinates of the splitting in adelic form, the Levi and unipotent elements of the stabiliser of
`range k`, the law of a mixed model, and points adapted to the splitting.

## Main definitions and results

* `New.hyperbolicSpace`: the hyperbolic space of rank `2 p` as a `New.Space`, that is, with an
  adelic frame that carries its Gram matrix to the standard form of signs `New.hyperbolicSigns p`
  (`p` times `+1`, `p` times `-1`).
* `New.Exchange.IsOrthoIntegral`: adelic matrices with orthonormal columns at the infinite places
  and integral finite part. The frame of `New.hyperbolicSpace` and its inverse are such
  (`New.Exchange.isOrthoIntegral_hyperbolicSpace`), and the property is stable under products, block
  sums and choice of columns.
* `New.Space.Splitting.levi`, `New.Space.Splitting.radicalElement`: Levi and unipotent elements;
  every `g` with `g k = k a` is a product of the two
  (`New.Space.Splitting.exists_eq_radicalElement_mul_levi`), and the unipotent elements make up the
  unipotent radical (`New.Space.Splitting.exists_eq_radicalElement_iff`).
* `New.Space.Splitting.IsAdapted`: elements of `G` adapted to a splitting and to `t` in `GL_p(𝔸)`;
  they exist (`New.Space.Splitting.exists_isAdapted_and_frame_eq`).
* `New.Space.Splitting.siegelParabolic_sup_symm_eq_top`: if `V₀` is zero, the stabilizers of the
  spans of `k` and of `l` generate the rational unitary group of `V`.
* `New.Space.Splitting.exists_isCompact_rat_mul_radicalElement_mem`: the rational points of the
  unipotent radical are cocompact.

Notions from other files:
* `New.stdForm E s`: the diagonal adelic matrix that is `diag s` at every infinite place and the
  identity at the finite places.
* `New.G.adeleMatrix`: the `n × n` adelic matrix of an element of the adelic unitary group
  `New.G E s`.
* `New.evalInf w`: evaluation of an adele at the infinite place `w`, a ring map to `ℂ`.
* `Ô E`: the integral finite adeles.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition` and `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-! ## Hyperbolic space; matrices orthonormal at infinity and integral -/

/-! ## Splitting along isotropic subspaces: Levi and unipotent parts -/

section Splitting

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.Function _root_.Function

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))

namespace Space.Splitting

/-! ### Adelic frames and dual coordinates -/

/-! ### The Levi subgroup, and composition of splittings -/

/-! ### The unipotent radical and the Levi decomposition -/

/-! ### The law of the mixed model, and adapted points -/

attribute [local simp] _root_.GRHReadable.New.Space.Splitting.conjTranspose_coord
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.levi
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.radicalElement
attribute [local simp↓] _root_.GRHReadable.New.Space.Splitting.radicalElement_mul
variable {D} in
/-- If the family `T` obeys the law of a mixed model, then translating by a vector `l c` along the
isotropic frame `l` of the splitting shifts the argument of `T` by `c`. -/
lemma IsMixedLaw.apply_rho_lAdelic_mulVec {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀} (hT : D.IsMixedLaw T)
    (x c : p → 𝔸 E) (f : 𝒮 V) : T x (V.ϱ (D.lAdelic *ᵥ c) f) = T (x + c) f := by
  -- The `k`- and `V₀`-coordinates of `l c` vanish and its `l`-coordinate is `c`.
  simp [hT x, mulVec_mulVec]

/-! ### Rational elements -/

end Space.Splitting

end New

end Splitting

/-! ## Two opposite parabolic subgroups generate the group of a split space -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic forms on definite unitary groups, their pairing and Harish-Chandra parameters

This file studies forms on the definite unitary group of a hermitian space. A weight `(κ, e)`
records, at each infinite place `τ`, the number `κ τ h` of columns of height `h` of a Young diagram
and the power `e τ` of the determinant.

## Main definitions and results

* `New.AlgForm`: functions `φ` on the finite adelic points `New.Gf` with `φ(γ g) = ρ(γ) φ(g)` for
  rational `γ`, where `ρ = New.Space.weightRep`, whose stabiliser under right translation is open;
  `New.algFormRep` is right translation.
* `New.algFormCoeff`, `New.ofAlgForm`: from a form `φ` to the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`,
  `ρ = New.conjWeylRep`, for any linear form `L` and for the pairing with `New.highestVector`.
* `New.smoothPairing`, `New.smoothPairing_formTranslation`: a pairing B of coefficient vectors
  invariant under `New.Space.weightRep` gives a pairing of forms, by integration over Γ\G_f,
  invariant under G_f.
* `New.IsHCParam.eq_hcParameter`, `New.IsHCParam.exists_decreasingPosition_eq`: the entries of a
  parameter `l` are those of `New.hcParameter`, in the decreasing order of `l`;
  `New.IsHCParam.lowestKType_eq`: the highest weight that `l` determines.
* `New.highestVector_cyclic`: for injective `l w` and signs all 1, the highest vector
  `New.highestVector` of `New.conjWeylRep` is cyclic (`New.span_translate_highestVector_eq_top`),
  and so is its dual (`New.span_gramForm_highestVector_comp_eq_top`).
* `New.IsHCParam.prod_formalDegree`: the product of the formal degrees `New.HCParam.formalDegree` is
  the dimension.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.embFin`: For a space (J, x), the homomorphism U(J)(E) → G_f sending γ to the finite
  part of x^{-1} γ x.
* `New.conjWeylRep`: The complex linear representation of weight (κ, e) of the product over places
  of the unitary groups of signs s, acting by the matrices `New.conjWeylMatrix`.
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `New.HCParam.dsCoeff`: The function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.

## Relation to the literature

Known result: algebraic modular forms on definite unitary groups, their invariant pairing and
Harish-Chandra parameters. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999).
-/

noncomputable section

/-!
## Harish-Chandra parameters, formal degrees and dimension

Facts on `New.IsHCParam κ e l`: the vector `l` lists, at each place and in some order, twice the
Harish-Chandra parameter `λ + ρ` of the weight `(κ, e)` of the compact group `U(n)`.
`New.hcParameter` is that vector as a decreasing sequence, and `New.decreasingPosition` is the
position of an index in it.
-/

section WeightParameter

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {N : ℕ} {l : Φ → HCParam (n := n) 1}

/-! ### Existence of parameters, and cyclicity of the highest vector -/

variable [DecidableEq Φ]

/-- Let each `l w` be injective, and let v⁺ = `New.highestVector κ l`. A linear form that kills all
translates ρ(x)v⁺ under the compact group (`USign 1` at each place, acting in weight (κ, e) by
ρ = `New.conjWeylRep`) is zero. -/
lemma eq_zero_of_forall_map_translate_highestVector_eq_zero [DecidableEq n]
    (hl : ∀ w : Φ, (l w).Injective) (e : Φ → ℤ) (f : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ x : Φ → USign 1, f (conjWeylRep κ e (s := 1) x (highestVector κ l)) = 0) :
    f = 0 := by
  exact LinearMap.ext fun u ↦ apply_eq_zero_of_mul_gramForm_highestVector hl e f u (by simp [hf])

/-! ### Positions in the decreasing order -/

/-! ### Consequences of `New.IsHCParam` -/

end New

end WeightParameter

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ShortIsotropicVectors
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Short isotropic vectors and means of theta functionals over isotropic subspaces

This file prepares the rapid decay of theta kernels under a support condition on Ψ, on the data
space of Hom(S, T), which carries the representation `New.pairWeil`. The datum v ⊗ Ψ ⊗ f₀ is
`integrated _ v (schrodingerOp _ P Ψ f₀)`, with v in Fock space, Ψ Schwartz–Bruhat above a set P
of finite places disjoint from its conjugate (`New.IsSchwartzBruhat`), and f₀ in the finite part
`New.Space.finitePart`. The argument is the one for cusp forms. At a point of large height the
lattice has a short isotropic vector, and θ is invariant under the rational maps of rank one
through it. The mean over the adelic maps of this kind vanishes by the support condition on Ψ
(`New.map_schrodingerOp_eq_zero_of_invariant`), and θ is close to this mean because the maps are
short (`New.Space.exists_norm_sub_subspaceMean_le`).

## Main definitions and results

* `New.Space.exists_short_isotropic`: If the height of `g` exceeds `2`, then the lattice of `S` at
  `g` contains a nonzero isotropic vector, written as a matrix with one column, of length at most
  `2 / height g` (`latticeBall`).
* `New.Space.exists_norm_sub_subspaceMean_le`: for vectors `z i` of the lattice at `g` of lengths
  at most `δ` spanning an isotropic subspace `Z`, a bounded functional invariant under the
  Heisenberg operators of `Z` is close, on data with finite part `f₀`, to its mean
  `New.Space.subspaceMean` over the adelic points of `Z` modulo the rational ones.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.

## Relation to the literature

Known; see `Lib.Weil.DualPair.KernelDecay` for sources.
-/

noncomputable section

namespace New

section KernelDecay

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Prod _root_.GRHReadable.New.G _root_.GRHReadable.New.IsDualFamily _root_.GRHReadable.New.Heisenberg _root_.ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

/-! ### Rational matrices in adelic coordinates, short vectors -/

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

/-! ### Supports -/

/-! ### Short isotropic vectors -/

section AdelicPoints

variable {E n ι : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype ι] {s : n → ℤˣ}
  (V : Space E n s)

/-- The mean over the adelic points of the span of vectors `z i` may be computed in the coordinates
`c ↦ ∑ c i • z i`, as a mean over adelic `c` modulo rational `c`, if the function is continuous and
periodic under the rational points. -/
lemma Space.subspaceMean_span_range {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) {F : (n → 𝔸 E) → ℂ}
    (hF : IsContPeriodic (V.ratPoints (Submodule.span E (Set.range z)))
      fun x : V.adelicPoints (Submodule.span E (Set.range z)) ↦ F x) :
    V.subspaceMean (Submodule.span E (Set.range z)) F =
      quotMean (New.ratVectors E ι) fun c : ι → 𝔸 E ↦ F (∑ i : ι, c i • V.vecAtPoint (z i)) := by
  have := V.compactSpace_adelicPoints_quotient (Submodule.span E (Set.range z))
  exact (quotMean_comp (New.ratVectors E ι) (V.adelicCombination z) hF
    (V.ratVectors_le_comap_adelicCombination z) (V.adelicCombination_surjective z)
    (V.continuous_adelicCombination z)).symm

end AdelicPoints

end KernelDecay

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.ZeroTerm
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.IsIntMatrix end GRHReadable.New.IsIntMatrix
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Zero term and mixed model of the Weil representation: slices and θ as a sum of slices

This file works with a splitting (Witt decomposition) `D` of `V = (range l ⊕ range k) ⊥ ι V₀`.
A vector `f` of `𝒮 V` is applied to an adelic vector `x` through its theta function:
`f x = θ (ϱ(x) f)` (`New.Space.theta_rho`). The file defines the zero term ev = `D.zeroTerm` :
𝒮 V → 𝒮 V₀ and the slices f[x] = `D.slice x f` = ev(ϱ(l x) f), and proves that the slices obey
the mixed law. It shows that zero terms can be taken in stages and that the zero term depends only
on `ι` and the span of `k`. It studies families obeying the mixed law at adapted points, bounds
sums of slices over rational points and writes θ_V as the sum of θ_{V₀} over the slices.

## Main definitions and results

* `New.Space.Splitting.zeroTerm`: the zero term `𝒮 V → 𝒮 V₀`, the mean of `f (ι y + k b)` over
  `b ∈ 𝔸^p / E^p`; `New.Space.Splitting.slice x` is `D.zeroTerm ∘L V.ϱ (D.lAdelic *ᵥ x)`.
* `New.Space.Splitting.tsum_enorm_slice_le`, `New.Space.Splitting.hasSum_theta_slice`:
  over the rational points `ξ`, `∑_ξ ‖f[ξ]‖ ≤ M ‖f‖` and `θ_V f = ∑_ξ θ_{V₀} (f[ξ])`.
* `New.Space.Splitting.IsAdapted.slice_omega_vacElem`: for `g` adapted to `t`, the slices of
  ω(g) vac are a nonzero constant times `‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum of `V₀`. The case
  of any `g` when `V₀` is zero needs the Iwasawa decomposition and is
  `New.Space.Splitting.exists_slice_omega_vacElem_of_isEmpty`, in
  `Lib.SiegelWeil.Formula.LagrangianZeroTerms`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ ιV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry ι from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Space.Splitting.IsMixedLaw`: The law T x (ϱ(la + ιw + kb) f) = β(2x + a, b) ϱ(w) T (x + a) f
  of a mixed Schrödinger model, for maps `T x : 𝒮 V → 𝒮 V₀` with `x` in `𝔸^p`.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ThetaInvariance` for sources.
-/

noncomputable section

namespace New.Space.Splitting

/-!
## Vacua and named finite data in the mixed model at adapted points

This section treats any family `T` of maps that obeys the law of a mixed Schrödinger model of a
splitting `V = l Eᵖ ⊕ V₀ ⊕ k Eᵖ` (`New.Space.Splitting.IsMixedLaw`), at a point `g` adapted to `t`
(`New.Space.Splitting.IsAdapted`). The slices `New.Space.Splitting.slice` are such a family.

* `New.Space.Splitting.IsAdapted.omega_projOn_adelic_of_isMixedLaw`: the values of `T` on a
  vector that is a vacuum above a set `S` of finite places and its conjugate.
* `New.Space.Splitting.IsAdapted.exists_omega_vacElem_of_isMixedLaw`: the law determines the values
  of `T` on ω(g) vac up to a constant.
* `New.Space.Splitting.IsAdapted.omega_schrodingerOp_of_isMixedLaw`: the datum named by `Ψ` becomes
  the datum named by the partial Fourier transform `New.Space.Splitting.sliceDatum` of `Ψ`.

`S.conjClosure` is the union of `S` and its conjugate, `idem S • x` the part of `x` above `S`,
`New.integralBox n S` the vectors integral on `S`, `New.finVec x` the adelic vector `(0, α x)`,
and `half` the finite adele `1/2`.
-/

section MixedModelNames

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.stdLattice _root_.Prod _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.IsIntMatrix _root_.GRHReadable.RingHom _root_.RingHom _root_.Complex _root_.GRHReadable.New.Fock

variable {E n n₀ p : Type*} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ}
  {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (S : Set (FinPlace E)) (g : G E s)
  (t : GL p (𝔸 E)) (Ψ : (n → 𝔸f E) → ℂ) (a : p → 𝔸f E) (w : n₀ → 𝔸f E) (b : p → 𝔸f E)

/-! ### Coordinates in the frame at `g` -/

/-! ### The law at the finite places -/

universe u_1 u_2 u_3 u_4

attribute [local simp] _root_.GRHReadable.New.Space.Splitting.smul_finFrameVector
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.star_dot_finFrameVector
/-- For a splitting `D` of `V` as `(l E^p ⊕ k E^p) ⊥ ι V₀`, a set `S` of finite places, `g` adapted
to `t` (`g⁻¹ (l (t⁻¹)ᴴ, k t, ι)` has orthonormal columns at every infinite place and integral finite
entries) and `T` obeying the law of a mixed Schrödinger model (`D.IsMixedLaw`), let `F = ω(g) P f`,
where `P = V.projOn S` is the mean of the finite Heisenberg operators over `Ô^n` above `S ∪ S̄` and
`S̄` is the set of conjugate places. For an adelic point `y`, the value `T (t⁻¹ᴴ y) F` vanishes
unless the finite coordinate `α⁻¹ y_f` (`New.finCoord`) is integral at every place of `S ∪ S̄`. In
that case it equals `V₀.projOn S (T (t⁻¹ᴴ y') F)`, where `y'` is `y` with its finite part above
`S ∪ S̄` removed. -/
lemma IsAdapted.omega_projOn_adelic_of_isMixedLaw {E : Type u_1} {n : Type u_2} {n₀ : Type u_3}
    {p : Type u_4} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
    {S : Set (FinPlace E)} {g : G E s} {t : GL p (𝔸 E)} {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀}
    (h_adapted : D.IsAdapted g t) (hT : D.IsMixedLaw T) (y : p → 𝔸 E) (f : 𝒮 V) :
    T (t.val⁻¹ᴴ *ᵥ y) (V.ω g (V.projOn S f)) =
      boxIndicator p S.conjClosure (finCoord y) •
        V₀.projOn S (T (t.val⁻¹ᴴ *ᵥ (y - finVec (idem S.conjClosure • finCoord y)))
          (V.ω g (V.projOn S f))) := by
  -- Split `y` into its real part `realVec a` and its finite part `finVec z`. The translation by
  -- the real part is moved into the vector as `ϱ r`, which commutes with `P`; then the case of a
  -- finite point, `IsAdapted.omega_projOn_of_isMixedLaw`, applies.
  set a : NumberField.InfinitePlace E × p → ℂ := realCoord y
  set z : p → 𝔸f E := finCoord y
  have h_split : y = realVec a + finVec z := by
    simpa [z, finVec, finCoord, funext_iff] using (realVec_realCoord_add y).symm
  let r : n → 𝔸 E := g⁻¹.adeleMatrix *ᵥ (D.lAdelic *ᵥ (t.val⁻¹ᴴ *ᵥ realVec a))
  have h_real : ∀ i : n, ∀ w ∈ S.conjClosure, (r i).2 w = 0 := by
    simp [r, Matrix.mulVec, dotProduct, realVec, snd_sum]
  have h_back : g.adeleMatrix *ᵥ r = D.lAdelic *ᵥ (t.val⁻¹ᴴ *ᵥ realVec a) := by
    simp [r, mulVec_mulVec, ← Matrix.mul_assoc, ← G.adeleMatrix_mul]
  have h_shift (x : p → 𝔸f E) :
      T (t.val⁻¹ᴴ *ᵥ (realVec a + finVec x)) (V.ω g (V.projOn S f)) =
        T (t.val⁻¹ᴴ *ᵥ finVec x) (V.ω g (V.projOn S (V.ϱ r f))) := by
    rw [projOn_rho _ h_real, omega_rho, h_back, hT.apply_rho_lAdelic_mulVec, mulVec_add, add_comm]
  have h_rest : y - finVec (idem S.conjClosure • z) =
      realVec a + finVec (idem S.conjClosureᶜ • z) := by
    rw [h_split, add_sub_assoc, idem_compl]
    simp [finVec, funext_iff, sub_mul, mul_sub]
  calc T (t.val⁻¹ᴴ *ᵥ y) (V.ω g (V.projOn S f))
    _ = T (t.val⁻¹ᴴ *ᵥ finVec z) (V.ω g (V.projOn S (V.ϱ r f))) := by rw [h_split, h_shift]
    _ = boxIndicator p S.conjClosure z • V₀.projOn S
          (T (t.val⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • z)) (V.ω g (V.projOn S (V.ϱ r f)))) :=
      h_adapted.omega_projOn_of_isMixedLaw hT z _
    _ = _ := by rw [h_rest, h_shift]

end MixedModelNames

/-!
## Sums over rational points, θ as a sum of slices, and the slices of the vacuum

* `New.Space.Splitting.exists_tsum_slice_le`: a bound on `∑_ξ ‖f[φ ξ]‖` along any additive map
  `φ`. The bound is `#(φ⁻¹B) · M · ‖f‖`, with a compact `B` and a constant `M` that are independent
  of `φ` and `f`; it may be infinite.
-/

end New.Space.Splitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelDecay
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rapid decay of theta kernels of unitary dual pairs under support conditions

This file proves that the theta kernel `New.pairTheta` of the dual pair U(S) × U(T), acting on
data on Hom(S, T) through `New.pairWeil`, decays rapidly under support conditions on the finite
datum `Ψ`. The kernel is `(g, h) ↦ θ (ω (g, h) φ)`, with `g` in the adelic group of `S` and `h` in
that of `T`. At a point of large height the proof uses short pairs of rational matrices
(`New.IsShortPair`) and the rational maps of rank one `dᵢ ⟨cⱼ, ·⟩` that they span.
`New.modDatum S T 𝔪 Ψ v` is the datum `v ⊗ Ψ ⊗ vac` on `Hom(S, T)`, where `Ψ` is a function on
matrices modulo an ideal `𝔪` prime to its conjugate (`New.Modulus`), and `New.pairTheta` is its
theta kernel on `U(S) × U(T)`.

## Main definitions and results

* `New.pairTheta_decay_of_onto`: rapid decay of the theta kernel on U(T) when Ψ is supported on
  surjective maps.
* `New.pairTheta_decay_of_injective`: rapid decay of the theta kernel on U(S) when Ψ is supported on
  injective maps.
* `New.pairTheta_modDatum_decay`: suppose some place divides `𝔪` and `Ψ` is supported on left
  invertible matrices. Then the kernel decays rapidly in the height of `g`, with polynomial growth
  in the height of `h`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.
* `New.Modulus.liftFn`: A function Ψ of vectors modulo 𝔪 read on finite adelic vectors x: Ψ of the
  reduction of the components of x at the places dividing 𝔪 if these are integral, else 0.
* `New.Space.coordMatrix` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the coordinates
  `g⁻¹ x⁻¹ c` at an adelic point `g` of a matrix `c` over `E`.
* `New.Space.adelicPoints` (in `Lib.Weil.DualPair.ShortIsotropicVectors`): the span over the
  adeles of the adelic vectors of the elements of a subspace `Z` of `V`.

## Relation to the literature

Theta kernels of unitary dual pairs, with functoriality, seesaw, growth and rapid decay, are known.
Here both spaces are hermitian and act on the maps between them. Decay is proved for data
supported on maps of full rank at split places, using small shifts along a short isotropic vector
instead of Siegel sets. Source: S. Kudla, Seesaw dual reductive pairs, Progr. Math. 46 (1984);
Harris, Kudla, Sweet, Theta dichotomy for unitary groups, J. Amer. Math. Soc. 9 (1996), section 1;
for decay, Kudla, Rallis, A regularized Siegel-Weil formula: the first term identity, Ann. Math. 140
(1994).
-/

noncomputable section

namespace New

section KernelDecay

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Prod _root_.GRHReadable.New.G _root_.GRHReadable.New.IsDualFamily _root_.GRHReadable.New.Heisenberg _root_.ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

/-! ### Short pairs -/

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {R : Type*} [CommRing R] [Nontrivial R]
  [Fintype p] [WeilData E] [Fintype q]

section ShortPair

variable {S : Space E n s} {T : Space E n' s'} {g : G E s} {h : G E s'} {d : Matrix n' p E}
  {c : Matrix n q E}

omit [WeilData E] in
/-- If `d` is invertible, the maps `dᵢ ⟨cⱼ, ·⟩` span the space of all maps `z cᴴ S.J`. -/
lemma mem_span_rankOneMaps_iff {d : Matrix n' n' E} (hd : IsUnit d) {c : Matrix n q E}
    (γ : n' × n → E) :
    γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col) ↔
      ∃ z : Matrix n' q E, matrixToVec (z * (cᴴ * S.J)) = γ := by
  obtain ⟨d, rfl⟩ := hd
  rw [← range_mulVecLin]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨d.val * vecToMatrix ξ, by simp [kronecker_mulVec_eq_matrixToVec]⟩
  · rintro ⟨z, rfl⟩
    use matrixToVec (d⁻¹.val * z)
    simp [kronecker_mulVec_eq_matrixToVec, ← Matrix.mul_assoc]

end ShortPair

end KernelDecay

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Lift
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts of forms: products of minors, edges, arrows between spaces of forms

This file studies theta lifts between spaces of automorphic forms on unitary groups. Over the reals,
`Ω` assigns operators on a Fock space to the points of a pair of real unitary groups, and `e`, `e'`
are kernels on the two groups; the forms of parameter `l` are those of type `New.typeKernel l s`. A
half edge relates `e` to `e'` through a Fock vector `Φ` and its lifts; an edge does so in both
directions. Edges together with finite data give arrows, data for which the global lift sends forms
to forms. The lift is equivariant under the finite points. The transposed lift is the lift for the
swapped kernel, and the descent `y' ↦ conj (transposed lift of conj y')` is the adjoint of the lift.

## Main definitions and results

* `New.isJointHighest_prod_det_pow_staircaseWeight`: a product of powers of nested minors, one nest
  for each sign, is nonzero, harmonic for both groups, and a highest weight vector for the rows and
  for the columns.
* `New.ParamsCorrespond`, `New.jointHarmonic`: parameters `l`, `l'` that correspond at every
  infinite place, and a chosen product of joint harmonics (`New.IsJointHarmonic`) for them.
* `New.IsHalfEdge`, `New.IsEdge`: `e` is a cusp kernel, and the integral of `⟨Φ, Ω (x, 1) Φ⟩`
  against `conj e` is not zero. The lift with `Φ` of a form of type `e` is a form of type `e'` once
  it has a level. The lift with each polynomial Fock vector is a real convolution of it. An edge has
  this both ways.
* `New.ParamsCorrespond.isEdge_jointHarmonic`: for corresponding parameters the chosen product is
  an edge for the real Weil representation.
* `New.formLift`, `New.IsArrow`: the lift on forms, and the data φ for which it sends forms of type
  e to forms of type e'.
* `New.IsEdge.isArrow`, `New.IsEdge.isForm_star_lift_swap`: an edge tensored with any finite datum
  gives arrows in both directions, and the descent sends forms of type e' to forms of type e.

Notions from other files:
* `New.Space`, `New.Space.lift`: a hermitian space with a point, given by a matrix J over E and x in
  GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places; the theta
  lift h ↦ ∫_{[S]} θ(ω(g, h)φ) y(g) dg of y with datum φ.
* `New.Space.IsForm`, `New.typeKernel`: a form of type e is a bounded automorphic function that
  right convolution (`New.realConv`) with e fixes; `typeKernel l s` is the product over the infinite
  places of the kernels `dsKernel` with parameters l.
* `New.Fock.fockSpace`, `New.Fock.polyVector`, `New.Fock.piTensor`: the Fock space on ℂ^ι with its
  L¹ norm, the vector (polynomial times Gaussian) of a polynomial, and the product of Fock vectors
  in separate variables.
* `New.integratedRep`: for a representation π of U(diag ε) by bounded operators and a function f,
  the operator π(f) with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists.

## Relation to the literature

Known result: Joint harmonics and global theta lifts between discrete series types. Here the
parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.
-/

noncomputable section

/-!
## Products of minors

Explicit harmonic highest vectors in the polynomial (Fock) model: polynomials in variables
`X (a, c)`, with rows `a : n`, all of sign `1`, and columns `c : r` of signs `s c`.
-/

namespace New

/-!
## Edges: archimedean data for theta lifts

* `New.isHalfEdge_of_oscillatorPair`: a tensor product of joint harmonics for oscillator pairs is a
  half edge.
-/

section Edge

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.MvPolynomial _root_.GRHReadable.New.Fock _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.Complex _root_.CompactlySupported _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] [DecidableEq ι]
  {s : n → ℤˣ} {t : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ) {η : ι → ℤˣ}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

/-! ### Corresponding parameters and the chosen joint harmonic -/

variable {γ γ' l l'}

variable {Ω e e' Φ} in
/-- Let `Φ` be a half edge for `Ω` from `e` to `e'`, and let `v` be a polynomial Fock vector. There
is one compactly supported `α` on `GInf E t` with the following property. Take any spaces `V`, `S`,
`T`, any theta kernel `Θ` with `Θ.ω ((x, 1), (x', 1))` acting on `V.integrated u f'` as `Ω (x, x')`
acts on `u`, any `f`, and any form `y` of type `e` (bounded automorphic, fixed by convolution with
`e` if `e` is integrable). Then the lift `F` of `y` with `V.integrated Φ f` is a form of type `e'`
if it has a level, and the lift with `V.integrated v f` is `realConv α F`. -/
theorem IsHalfEdge.lift_isForm_and_eq_realConv (h_edge : IsHalfEdge Ω e e' Φ)
    (v : fockSpace (realSigns E η)) (hv : v ∈ range (polyVector (realSigns E η))) :
    ∃ α : C_c(GInf E t, ℂ), ∀ {V : Space E ι η} {S : Space E n s} {T : Space E n' t}
      {y : G E s → ℂ} {f : 𝒮 V} (Θ : ThetaKernel (𝒮 V) S T),
      (∀ (x : GInf E s) (x' : GInf E t) (u : fockSpace (realSigns E η)) (f' : 𝒮 V),
        Θ.ω ((x, 1), (x', 1)) (V.integrated u f') = V.integrated (Ω (x, x') u) f') →
      S.IsForm e y →
      let F : G E t → ℂ := S.lift Θ (V.integrated Φ f) y
      (∀ K : OpenSubgroup (Gf E n'), HasLevel F K → T.IsForm e' F) ∧
        S.lift Θ (V.integrated v f) y = realConv α F := by
  obtain ⟨α, hα⟩ := h_edge.exists_lift_eq_realConv v hv
  exact ⟨α, fun Θ hΘ hy ↦ ⟨h_edge.isForm_lift Θ hΘ hy, hα Θ hΘ hy⟩⟩

/-! ### Products of joint harmonics are edges -/

end Edge

/-!
## Arrows: the theta lift on forms, equivariance and adjoints

The theta lift as a linear map between spaces of forms. A theta kernel K for spaces S and T
(`New.ThetaKernel`) consists of a representation ω of the pair of their adelic unitary groups and a
functional θ, and `New.Space.lift` integrates a function on the first group against the kernel
θ(ω(g, h)φ). `New.Space.Form S e` is the space of forms of type e on S (`New.Space.IsForm`), and
`New.ThetaKernel.swap` exchanges the two groups, so that its lifts are the transposed lifts.
-/

section Arrow

open _root_.ComplexConjugate _root_.GRHReadable.New.Space _root_.InnerProductSpace _root_.Submodule _root_.LinearMap

namespace IsArrow

end IsArrow

end Arrow

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.DescentVanishing
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vanishing theta descents for unitary groups: Fourier coefficients and periods

This file defines the predicate `New.SiegelWeil.DescentsVanish`, the vanishing of all theta descents
of a function on `U(V)(𝔸)` to `U(W)(𝔸)` for data that are vacua above given places. It studies the
Fourier coefficients of theta lifts between unitary groups along the centre of the unipotent
radical. These coefficients are written as sums over rational frames. Then, for an invertible Gram
matrix, Witt's theorem writes them as integrals modulo a stabiliser.

## Main definitions and results

* `New.SiegelWeil.DescentsVanish`: the descents of `Y` vanish for all data that are vacua above the
  places of `S`.
* `New.Space.Splitting.centreCoeff_integral_eq_tsum`: the coefficient at `j β` keeps the frames `x`
  with Gram matrix `β`.
* `New.SiegelWeil.integral_blockEmb_eq_zero_of_descentsVanish`: split `V = V″ ⊕ V°` into blocks of
  ranks `n₁` and `n₂`. Let `o₁` be the frame of `V″` and `I(h)` the period over `[U(V°)]` of the
  right translate by `h`. The vanishing of a Fourier coefficient of the descents makes `I`, times a
  weight, orthogonal to every additive character of the frame `h⁻¹ o₁` that ignores its components
  at the places of `T` and their conjugates, hence, by Stone–Weierstrass, to every continuous
  function of these characters. On the support of the weight `I` is such a function, so it vanishes
  there.

Notions from other files:
* `New.𝒮`: the Banach space of data on which the Weil representation of a hermitian space acts;
  `New.Space.projOn` projects it on the vectors that are vacua above a set of finite places and
  their conjugates.
* `New.pairTheta W V a b f`: the theta kernel on `U(W)(𝔸) × U(V)(𝔸)` of a datum `f` on `Hom(W, V)`,
  twisted by the characters `a`, `b` of `U(1)`. `New.pairThetaKer` bundles it, and `New.Space.lift`
  for `(pairThetaKer W V a b).swap` integrates a function on `U(V)(𝔸)` against it.
* `New.Space.Splitting.radicalCentre`: the parametrisation of the centre of the unipotent radical by
  adelic `p × p` matrices; `centreCoeff T F g` is the mean of `ψ (tr (T M)) * F (z M * g)` over the
  `M` modulo rational matrices, `z` being this parametrisation.
* `New.WeilData.upsilonU1`: the restriction of the splitting character υ to the norm-one ideles.

## Relation to the literature

Known result: Fourier coefficients of theta lifts as periods over stabilisers. Here a single
non-degenerate coefficient of a theta lift to a split unitary group is unfolded once by Witt's
theorem. Hence a form on the definite U(n) orthogonal to the theta kernels of the split space has
zero period over the complementary unitary group. Source: P. Walls, The theta correspondence,
periods of automorphic forms and special values of standard automorphic L-functions, arXiv
1501.01565 (2015), Prop. 2.1.1; S. Rallis, On the Howe duality conjecture, Compositio Math. 51
(1984) 333–399.
-/

/-! ## Vanishing of descents -/

namespace New.SiegelWeil

open _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

variable {W : Space E n s} {a : AutChar E}

/-- Translations: let `Y` be an automorphic function on `U(V)(𝔸)` whose descents to `U(W)` vanish
for data that are vacua above `S`. If `h₀` is integral (lies in `localIntGL m w`) at every place `w`
of `S`, then the descents of the right translate of `Y` by `h₀` vanish as well. -/
lemma DescentsVanish.comp_mul_right {V : Space E m t} {S : Set (FinPlace E)} {Y : G E t → ℂ}
    (h_vanish : DescentsVanish W V a S Y) (hY : V.IsAutomorphic Y) {h₀ : G E t}
    (hh₀ : ∀ w ∈ S, h₀.2.atPlace w ∈ localIntGL m w) :
    DescentsVanish W V a S fun h : G E t ↦ Y (h * h₀) := by
  intro f hf
  -- The descent of the translate by `f` is the descent of `Y` by `ω(1, h₀⁻¹) f`.
  have h_move : lift (pairThetaKer W V a 1).swap f (fun h ↦ Y (h * h₀)) =
      lift (pairThetaKer W V a 1).swap (pairWeil W V a 1 (1, h₀⁻¹) f) Y := by
    simpa using ((pairThetaKer W V a 1).swap.lift_omega_left hY h₀⁻¹ (φ := f)).symm
  -- The datum `ω(1, h₀⁻¹) f` is again vacuum above `S`, as `h₀` is integral there.
  rw [h_move]
  exact h_vanish _ (projOn_pairWeil hf (1, h₀⁻¹) fun w hw ↦
    G.onHom_atPlace_mem (by simp) (by simpa using inv_mem (hh₀ w hw)))

/-- To show that all descents of `Y` by data that are vacua off a set `Σ` of places vanish, it is
enough to test special data. Here `V` is definite, `A` is a set of finite places disjoint from its
conjugate, and `Σ = A.conjClosure` consists of the places of `A` and their conjugates. For a
Schwartz–Bruhat function `Ψ` above `A`, the operator `schrodingerOp A Ψ` is the combination of
finite Heisenberg operators with which `Ψ` acts on the data. The special datum of `(P, Ψ)` applies
it to the vacuum `vacElem` of `Hom(W, V)`, and then integrates (`integrated`) the real Heisenberg
operators against the Fock vector `polyVector _ P` of the polynomial `P`, with the signs
`realSigns E (homSigns s 1)` of the coordinates at infinity. -/
lemma DescentsVanish.of_schrodingerOp {V : Space E m 1} {A : Set (FinPlace E)}
    (hA : A.IsConjDisjoint) {Y : G E 1 → ℂ} (hY : V.IsAutomorphic Y)
    (h_special : ∀ (P : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ)
      (Ψ : (m × n → 𝔸f E) → ℂ) [IsSchwartzBruhat A Ψ],
      lift (pairThetaKer W V a 1).swap
        (integrated (W.hom V) (polyVector (realSigns E (homSigns s 1)) P)
          (schrodingerOp (W.hom V) A Ψ (vacElem (W.hom V)))) Y = 0) :
    DescentsVanish W V a A.conjClosureᶜ Y := by
  intro f hf
  funext g
  -- The descent at `g` is a bounded functional `L g` of the datum, so it suffices to test the data
  -- `v_P ⊗ ρ(x) vacElem` with `x` finite and supported on `Σ`.
  obtain ⟨L, hL⟩ : ∃ L : G E s → 𝒮 (W.hom V) →L[ℂ] ℂ, ∀ (φ : 𝒮 (W.hom V)) (k : G E s),
      lift (pairThetaKer W V a 1).swap φ Y k = L k φ :=
    (pairThetaKer W V a 1).swap.exists_clm_lift (hY.mem_rapidFunctions fun _ _ ↦ rfl)
  rw [hL, Pi.zero_apply]
  refine map_eq_zero_of_map_integrated_eq_zero (W.hom V) hf fun P x hx ↦ ?_
  -- `ρ(x) vacElem` is a multiple of the image of `vacElem` under an operator `schrodingerOp A Ψ`.
  have hx_idem : idem A.conjClosure • x = x := by aesop (add simp idem_apply)
  have h_multiple : (W.hom V).finHeisenbergOp x (vacElem (W.hom V)) = stdLattice.semichar x •
      schrodingerOp (W.hom V) A (schrodingerAct A x (boxIndicator (m × n) A))
        (vacElem (W.hom V)) := by
    simp [schrodingerOp_schrodingerAct_boxIndicator hA, hx_idem, finHeisenbergOp]
  rw [h_multiple, map_smul, map_smul, ← hL, h_special, Pi.zero_apply, smul_zero]

end New.SiegelWeil

/-!
## Fourier coefficients of a theta integral via rational frames

Fourier coefficients of the theta lift of `y` from `U(V)` to `U(W)`, where `W` has the splitting `D`
(`New.Space.Splitting`) with isotropic frames of rank `p`. The element `j` of `E` is the imaginary
element of `New.WeilData`.
-/

/-!
## Vanishing of periods over a block subgroup

`stdSpace E n` is the definite space with Gram matrix `1`, and `(stdSpace E n).Γ` is its group of
rational points. `(stdSpace ..).quotMeasure` is the measure on the quotient by it. `New.G.blockEmb`
is the block-diagonal embedding of `U(n₁) × U(n₂)` in `U(n)`. The three groups are those of `V″`,
`V°` and `V = V″ ⊕ V°`.

The Fourier coefficient at the unit matrix is unfolded and integrated over `[U(n₂)]`
(`DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero`). Then the datum is varied, and the
Stone–Weierstrass theorem replaces the characters `ψ_u` by a continuous function `χ` of them that
equals the complex conjugate of the period wherever `frameWeight` is nonzero, so
`frameWeight · |I|²` has integral zero.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeTransfer
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.CharUnramifiedAt end GRHReadable.New.CharUnramifiedAt
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke polynomials pass through a theta lift

Let `w` be a split place of norm q, let S and T be hermitian spaces of ranks n and n + k, and let
the characters `a`, `b` be unramified at `w`. On the vacuum at `w` of the Weil representation
`New.pairWeil S T a b`, the Hecke operators of S and of T count subspaces of the kernels of an
integral matrix and of its transpose modulo `w`. By the q-binomial theorem the Hecke polynomial for
T at `w` is then the rescaled polynomial for S at w̄ times ∏_{l<k}(1 − q^l X), which is
`New.SiegelWeil.qPochhammer q k X`. This identity passes to theta lifts.

## Main definitions and results

* `New.AutChar.frobValue`: the complex number `χ(ϖ_w) q_w^(N/2)`, with
  `χ = New.AutChar.spaceChar a N` and `N = Fintype.card n`.
* `New.SiegelWeil.heckePolyOp_pairWeilTarget`: the identity on the vacuum.
  `New.SiegelWeil.hecke_transfer_of_equivariant` is its image under an equivariant linear map.
* `New.SiegelWeil.hecke_transfer_of_pairing`, `New.SiegelWeil.lift_swap_heckePolyOp`: the transfer
  through an equivariant bilinear map and through the transposed theta lift.
* `New.SiegelWeil.hasHeckePolynomial_of_pairing`, `New.SiegelWeil.hasHeckePolynomial_formLift`: the
  Hecke polynomial of a lift.
* `New.SiegelWeil.hasHeckePolynomial_qPochhammer`: the Hecke polynomial of a fixed vector.

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.
* `New.ofSplitPlace`: the map GL_n(E_w) → G_f, g ↦ the unitary element that is g at w and 1 off w,
  w̄.
* `New.LocField`: the completion E_w of E at the finite place w.

## Relation to the literature

Known result: the unramified theta correspondence for GL_n, stated for operators. Compare R. Howe,
θ-series and invariant theory, Corvallis 1979; S. Rallis, Langlands' functoriality and the Weil
representation, Amer. J. Math. 104 (1982); S. Kudla, On the local theta-correspondence, Invent.
Math. 83 (1986).
-/

/-!
## The value at a uniformiser of the character attached to a character of [U(1)]

In this section, `a` is a character of `[U(1)]` (`New.AutChar`), `n` is a finite index type of
cardinality `N`, and `w` is a finite place.
-/

/-!
## Transfer of Hecke polynomials through the Weil representation

The Hecke polynomial `New.heckePolyOp π hw X` is the operator ∑_i (−X)^i q^(i choose 2) T_{w,i};
`New.heckePolyCoeff X U` = (−X)^i q^(i choose 2) for a subspace U of dimension i, and
`New.basicCosetRep U` is a coset representative in T_{w,i} with kernel U mod w.

Here `hw` is a proof that w is split.

`New.pairWeil S T a b` is the Weil representation of U(S) × U(T) twisted by the characters a, b; a
vacuum at w is a datum fixed by `projOn {w}`, the averaging operator over integral vectors at w and
w̄; K_w = `New.maxCompactAt n w` is the part above w and w̄ of the maximal compact subgroup.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.HeckeChar _root_.Valued _root_.GRHReadable.New.Space _root_.GRHReadable.New.G _root_.GRHReadable.New.CharUnramifiedAt
open _root_.Finset hiding card
open _root_.GRHReadable.Finset

section Transfer

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {w : FinPlace E} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k : ℕ}

/-! ### Hecke polynomials as sums over subspaces of the residue space -/

namespace SiegelWeil

/-! ### The Hecke polynomials on the vacuum -/

variable [WeilData E]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {f : 𝒮 (S.hom T)} {p : ℂ → ℂ}

/-! ### Transfer through equivariant maps and lifts -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Hecke transfer through the transposed theta lift, which sends functions on the group of T to
functions on the group of S. Let w be split of norm q, S of rank n, T of rank m = n + k, and a, b
unramified at w̄. Let f be a vacuum at w̄, that is, fixed by the averaging operator `projOn {w̄}`
over integral vectors at w and w̄, and let y be automorphic of rapid decay on the group of T and,
for right translation `finRightRep` by the finite adelic group, K_w-fixed. Then the lift F of y is
K_w-fixed, and the lift of P_w(X) y is ∏_{l<k}(1 − q^l αX) · P_w(q^k αβ⁻¹X) F. Here
P_w(X) = ∑_{i ≤ rank} (−X)^i q^{i choose 2} T_{w,i} is `New.heckePolyOp`,
α = `a.frobValue n (star w)` and β = `b.frobValue m (star w)` (χ(ϖ_{w̄}) q^{N/2} for the Hecke
character χ attached to a, resp. b, in rank N = n, resp. m). -/
lemma lift_swap_heckePolyOp (hk : card m = card n + k) (hw : w.IsSplit)
    (ha : CharUnramifiedAt a.baseChange.finPart (star w))
    (hb : CharUnramifiedAt b.baseChange.finPart (star w))
    (hf : (S.hom T).projOn {star w} f = f) {y : G E t → ℂ} (hy_rapid : y ∈ T.rapidFunctions)
    (hy_sph : y ∈ sphericalAt (finRightRep E t) w) :
    lift (pairThetaKer S T a b).swap f y ∈ sphericalAt (finRightRep E s) w ∧
    ∀ X : ℂ,
      lift (pairThetaKer S T a b).swap f (heckePolyOp (finRightRep E t) hw X y) =
        qPochhammer w.q k (a.frobValue n (star w) * X) •
          heckePolyOp (finRightRep E s) hw
            (w.q ^ k * a.frobValue n (star w) / b.frobValue m (star w) * X)
            (lift (pairThetaKer S T a b).swap f y) := by
  -- The groups change roles. The Hecke polynomial of `T` moves from `y` to the datum `f`, from `w`
  -- to `star w`, where the identity for the vacuum turns it into the polynomial of `S` at `w`.
  set Θ : ThetaKernel (𝒮 (S.hom T)) T S := (pairThetaKer S T a b).swap
  let ρ : Representation ℂ (Gf E m) T.rapidFunctions.toSubmodule :=
    T.rapidFunctions.toRepresentation
  lift y to T.rapidFunctions.toSubmodule using hy_rapid
  -- The map `Θ.liftBilin` that sends a datum to the operator `y ↦ lift Θ f y` is equivariant.
  have h_equiv (g : Gf E n) (h : Gf E m) :
      Θ.liftBilin (pairWeil S T a b ((1, g), 1, h) f) =
        Representation.linHom 1 (finRightRep E s) g (ρ.linHom 1 h (Θ.liftBilin f)) := by
    ext ⟨v, hv_aut, hv_rapid⟩ x
    change lift Θ (Θ.ω ((1, h), (1, g)) f) v x =
      lift Θ f (fun u : G E t ↦ v (u * (1, h⁻¹))) (x * (1, g))
    rw [Θ.lift_equivariant (hv_aut.comp_mul_right (1, h⁻¹)) f (1, h) (1, g) x]
    simp [mul_assoc, Prod.mk_one_one]
  obtain ⟨h_source, h_target, h_transfer⟩ :=
    hecke_transfer_of_equivariant hk ha hb hw.star hf Θ.liftBilin
      (Representation.linHom 1 (finRightRep E s)) (ρ.linHom 1) h_equiv
  rw [sphericalAt, maxCompactAt, Gf.supportedOn_star] at h_source h_target
  have h_sph : Θ.liftBilin f y ∈ sphericalAt (finRightRep E s) w :=
    fun κ ↦ LinearMap.congr_fun (h_source κ) y
  refine ⟨h_sph, fun X ↦ ?_⟩
  set X' : ℂ := w.q ^ k * a.frobValue n (star w) / b.frobValue m (star w) * X
  have hy_sph' : y ∈ sphericalAt ρ w := fun κ ↦ Subtype.ext (hy_sph κ)
  have h_coe : heckePolyOp (finRightRep E t) hw X y = ↑(heckePolyOp ρ hw X y) :=
    (map_heckePolyOp (Submodule.subtype _) X fun _ _ ↦ rfl).symm
  -- Evaluation of an operator at a function is an invariant pairing.
  have h_adjoint : Θ.liftBilin f (heckePolyOp ρ hw X y) =
      heckePolyOp (ρ.linHom 1) hw.star X (Θ.liftBilin f) y :=
    heckePolyOp_adjoint hw .applyₗ hy_sph' h_target (by simp) X
  have h_vacuum : heckePolyOp (ρ.linHom 1) hw.star X (Θ.liftBilin f) =
      qPochhammer w.q k (a.frobValue n (star w) * X) •
        heckePolyOp (Representation.linHom 1 (finRightRep E s)) hw X' (Θ.liftBilin f) := by
    simpa [X'] using h_transfer X
  -- Evaluation at `y` commutes with the action of the group of `S` on the values.
  have h_eval : heckePolyOp (Representation.linHom 1 (finRightRep E s)) hw X' (Θ.liftBilin f) y =
      heckePolyOp (finRightRep E s) hw X' (Θ.liftBilin f y) :=
    map_heckePolyOp (.applyₗ y) X' (by simp)
  rw [h_coe]
  change Θ.liftBilin f (heckePolyOp ρ hw X y) =
    qPochhammer w.q k (a.frobValue n (star w) * X) •
      heckePolyOp (finRightRep E s) hw X' (Θ.liftBilin f y)
  rw [h_adjoint, h_vacuum, LinearMap.smul_apply, h_eval]

end SiegelWeil

/-! ### The Hecke polynomial of a character -/

end Transfer

/-! ### A maximum principle -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.AuxiliaryPair
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Descent pairs: descent data for theta lifts to definite unitary groups

This file sets up the theta lift from U(W), with W of rank r, to the definite group U(V), with
V = `New.stdSpace` of rank n > r, and the descent from V to W. One structure, `New.DescentPair`,
holds the data: the places of the level, the space W, an embedding of the indices of its basis into
those of V, a numbering of its basis vectors, the numbers of columns k⁺ and k⁻, and a character of
U(1)(𝔸) with its weight and tame part. The level sits at two finite families of split places
(`New.LevelPlaces`): M, the chosen places `chosenPlace`, and Q, the places `twistPlace` of the
twist. The residue field at w is k_w = `New.ResField w`. The finite datum Ψ_bl ⊗ vac is a vector of
the Weil representation `New.pairWeil` on `Hom(W, V)`: the block datum Ψ_bl, a function of the
reductions of a matrix at M and Q, with the vacuum at the other finite places.

For a descent pair `O`, the character of the descent datum is `O.u1Char`, with weight `O.weight` and
tame part `O.tamePart`. The highest weight of the forms on V is `(O.columnCount, O.detExp)`, given
by numbers of columns. Vectors of the representation of this weight are written ξ, and forms on V
are written Ξ.

## Main definitions and results

* `New.DescentPair`: the data of a descent pair; `New.DescentPair.FormV`: its forms on V, with the
  action `New.DescentPair.formAction` of ∏_M GL_r and the Hecke polynomial
  `New.DescentPair.heckePolyOnForms`.
* `New.DescentPair.fockPoly`, `New.DescentPair.blockDatum`, `New.DescentPair.conjKernel`,
  `New.DescentPair.normalizedDescent`: the Fock polynomial of a vector, the finite datum Ψ_bl ⊗ vac,
  the conjugate theta kernel as a linear form on weight vectors, and the normalized descent from
  forms on V to functions on U(W)(𝔸).
* `New.DescentPair.blockDatum_eq_sum_modDatum`: Ψ_bl ⊗ vac is the sum of the translates of Ψ¹ ⊗ vac,
  with Ψ¹ = `New.DescentPair.identityBlockIndicator`, by lifts (`New.LevelPlaces.twistResidueLift`)
  of the inverses of the elements of `∏ GL(k_w)` over `Q` (`New.LevelPlaces.TwistGL`).
* `New.DescentPair.paramV`, `New.DescentPair.isHCParam_paramV`: the doubled parameter `l'` of the
  weight of forms on `V`.
* `New.DescentPair.FitsParams`: the data of a descent pair `O` are those of a parameter `l` on `W`
  and `l'` on `V`.
* `New.DescentPair.FitsParams.exists_isJointHarmonic`, `New.DescentPair.FitsParams.isEdge`: then the
  polynomial of the highest vector is a product of joint harmonics (staircases of minors), so it is
  an edge from `l` to `l'`.
* `New.DescentPair.normalizedDescent_eq_smul_star_lift_swap`: the normalized descent
  `New.DescentPair.normalizedDescent`, defined by a class sum, is a multiple of the descent by the
  datum of the highest vector, the conjugate of the transposed lift (`New.Space.lift` from `V` to
  `W`) of the conjugate form.

Notions from other files:
* `New.levelOf w H`: the subgroup of K₀ = `New.stdLevel` of the elements whose reductions at the
  places `w i` form an element of H.
* `New.levelSpace π K χ`: the vectors on which each k in K acts through π by the scalar χ(k).
* `New.HasHeckePolynomial π hw p y`: y is spherical at the split place w, and the Hecke polynomial
  at T acts on it by p(T).
* `New.IsJointHarmonic`: a nonzero polynomial that is highest, of the lowest K-types, for the row
  and the column actions and harmonic in both directions.

## Relation to the literature

See `Lib.Adelic.Unitary.CongruenceLevels` for sources.
-/

noncomputable section

namespace New

/-!
## Descent pairs, their level and their lifts

Block 0 is the image of the embedding r ↪ n, block 1 the rest (`New.rangeParabolic`).

* `New.DescentPair.HasLiftHeckePolynomial`: a form on V has the Hecke polynomials of a lift of a
  given eigensystem.
-/

section DescentPair

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.ComplexConjugate _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Rows _root_.Sum

/-! ### Descent pairs and their forms on V -/

namespace DescentPair

/-! ### The theta kernel and the normalized descent -/

/-! ### Hecke polynomials -/

end DescentPair

end DescentPair

/-!
## The block datum as a sum of translates, and the action of the level on it

In this section `n` indexes the basis of `W` and `n'` that of `V`.

* `New.DescentPair.identityBlockIndicator`: the function Ψ¹, which is Ψ_bl with the character of the
  determinant at each place of `Q` replaced by the indicator of the identity block.
-/

end New

/-!
## The real datum and the normalized descent

This section starts from the real data of a descent pair `O : New.DescentPair` (a space `W` of rank
`r` with signs `O.signs`, and `V = I_n` definite of larger rank), whose Fock polynomials are
`New.DescentPair.fockPoly`.

Throughout, r₋ = `card {c // O.signs c = -1}` is the number of minus signs of `W`, k⁺ and k⁻ are
`O.colsPlus` and `O.colsMinus`, and P_ξ is `O.fockPoly ξ`.
-/

namespace New.DescentPair

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.GRHReadable.New.«GL» _root_.MvPolynomial _root_.GRHReadable.New.Exchange
open _root_.NumberField (InfinitePlace)

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-! ### The action of the real points of `U(V)` -/

/-! ### Joint harmonics and the edge -/

variable (O : DescentPair E r n) [WeilData E]

/-! ### The descent as the conjugate of a lift -/

/-- The normalized descent θΞ = `O.normalizedDescent Ξ`, for a form `Ξ : O.FormV` on V, equals
d · [`stdLevel` : `O.levelGroup`] times the descent of Ξ♮ from V to W by the datum
`O.fockDatum v⁺` = v_{P_{v⁺}} ⊗ `O.blockDatum`. Here d, the dimension of the Weyl module of
`O.columnCount`, is the number of elements of `WeylIndex n O.columnCount`. v⁺ is the highest vector
for `O.paramV`. Ξ♮ = `ofAlgForm O.paramV 1 Ξ` is the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) Ξ(g_f)⟩ on U(V)(𝔸),
the signs 1 saying that V is definite. -/
lemma normalizedDescent_eq_smul_star_lift_swap (Ξ : O.FormV) :
    O.normalizedDescent Ξ = (Fintype.card (WeylIndex n O.columnCount) * stdLevelIndex O.levelGroup :
      ℂ) •
      star (lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV))
        (star (ofAlgForm O.paramV 1 Ξ.val))) := by
  ext y
  let v : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  let Φ : G E (1 : n → ℤˣ) → ℂ :=
    star fun x ↦ pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star v)) (y, x)
  -- The conjugate lift at `y` is the integral of the conjugate kernel `Φ` against the form.
  have h_lift :
      star (lift O.pairThetaKernel.swap (O.fockDatum v) (star (ofAlgForm O.paramV 1 Ξ.val))) y =
        ∫ x, Φ x * ofAlgForm O.paramV 1 Ξ.val x ∂(stdSpace E n).quotMeasure := by
    simp [lift, ← integral_conj, Φ, v, star_highestVector, pairTheta]
  have h_aut : (stdSpace E n).IsAutomorphic Φ := by
    obtain ⟨K, K', h_level⟩ := exists_level_pairWeil O.charW O.charV O.blockDatum.prop
    refine (O.pairThetaKernel.swap.isAutomorphic K' (fun k hk ↦ ?_) y).conj
    change pairWeil O.W (stdSpace E n) O.charW O.charV ((1, 1), 1, k) (O.fockDatum (star v)) = _
    rw [pairWeil_integrated_fin, h_level 1 (one_mem K) k hk]
  -- `Φ (x, g)` is `O.conjKernel y g` of the translate of the highest vector by the real point `x`.
  have h_real (x : GInf E (1 : n → ℤˣ)) (g : Gf E n) :
      Φ (x, g) = O.conjKernel y g (conjWeylRep O.columnCount O.detExp x v) := by
    have h_move : pairWeil O.W (stdSpace E n) O.charW O.charV (1, x, 1) (O.fockDatum (star v)) =
        O.fockDatum (star (conjWeylRep O.columnCount O.detExp x v)) := by
      simpa using O.omega_fockDatum_star x 1 v
    simp [conjKernel, Φ, ← h_move, ← pairTheta_mul]
  -- The function `g ↦ O.conjKernel y g (Ξ g)` is invariant under the level, so its integral over
  -- the finite points is the class sum that defines `O.normalizedDescent`.
  have h_inv : O.levelGroup ≤ rightStabilizer fun g : Gf E n ↦ O.conjKernel y g (Ξ.val.val g) := by
    intro k hk g
    have h_law := O.conjKernel_equivariant 1 ⟨k, hk⟩ (Ξ.val.val g) y g
    rw [← levelSpace_smoothFormRep_apply Ξ.prop] at h_law
    simpa using h_law
  rw [Pi.smul_apply, h_lift,
    integral_mul_eq_classIntegral O.isHCParam_paramV O.levelGroup h_aut (O.conjKernel y) h_real,
    classIntegral_eq_classSum h_inv]
  simp [field, normalizedDescent, -Fintype.card_pi]

end New.DescentPair

/-!
## Residue rings and level indices for the modulus of level places

`X.levelModulus 1` is the product of the places of `X : New.LevelPlaces E`; we consider its quotient
ring.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.FalseLifts.HyperbolicPlaneStep
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vanishing of theta descents from W to W plus hyperbolic planes

`New.SiegelWeil.DescentsVanish W V a S Y` says that all theta descents of a function `Y` on
`U(V)(𝔸)` to `U(W)(𝔸)` vanish. The descents are twisted by the character `a` of `U(1)`, with data
that are the vacuum at the places of `S` and their conjugates. This file proves the inductive step
`New.SiegelWeil.descentsVanish_add_planes`: the vanishing passes from `W` to `W'`, the sum of `W`
and hyperbolic planes, each plane multiplying `a` by `New.WeilData.upsilonU1`. This holds when `V`
is definite of large rank and `Y` is killed by a Hecke polynomial at a suitable point.

## Main definitions and results

* `New.SiegelWeil.descentsVanish_add_planes`: The inductive step of the tower of descents.
* `New.SiegelWeil.eq_zero_of_heckePolyOp_eq_zero`: Small roots: let `F` be a bounded function on
  the adelic unitary group of signs `t`, of rank `card m`, that is spherical at the split place
  `w` of norm `q`. If the Hecke polynomial at `w`, taken at a point `X` with
  `q ^ (card m + 1) * |X| ≤ 1`, kills `F`, then `F` is zero.

## The steps of the argument

* The inductive step `New.SiegelWeil.descentsVanish_add_planes`: the zero term contributes nothing
  (`New.SiegelWeil.DescentsVanish.integral_homSlice_eq_zero`), the rest is bounded
  (`New.SiegelWeil.exists_norm_theta_sub_zeroTerm_le`), the descent inherits a Hecke equation
  (`New.SiegelWeil.lift_eq_zero_of_heckePolyOp_eq_zero`), and its root is too small
  (`New.SiegelWeil.eq_zero_of_heckePolyOp_eq_zero`).

Notions from other files:
* `New.pairWeil`: the Weil representation of U(W) × U(V) on the data space 𝒮(Hom(W, V)), twisted by
  two characters of U(1); `New.Space.θ` is the theta functional on that space.
* `New.Space.projOn`: the projection whose fixed vectors are the data that are the vacuum at the
  places of a set `S` and their conjugates. For `S` the complement of the places of the level and
  their conjugates, these are the test vectors.
* `New.heckePolyOp`: the operator ∑ (−X)^i q^(i choose 2) T_{w,i}, q the order of the residue field
  at w; `New.sphericalAt π w` is the space of vectors spherical at w.
* `New.Space.Splitting`: `D : W'.Splitting W p` writes `W'` as `W` plus `card p` hyperbolic planes,
  with isotropic frame `D.k`; it is adapted (`IsBaseAdapted D`) if its adelic frames are orthonormal
  at the infinite and integral at the finite places. `D.homSource V` is the splitting of
  `Hom(W', V)` that it induces, `D.zeroTerm` is the constant term along the isotropic frame, and the
  slice `D.homSlice V x` is the zero term of the translate by `x`, a datum on `Hom(W, V)`.

## Relation to the literature

See `New.OneLift.FalseLifts.PeriodsOfFalseLifts` for related work.
-/

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Real _root_.GRHReadable.New.G _root_.GRHReadable.New.Fock

variable {E r n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : r → ℤˣ}
  {t : m → ℤˣ} {W : Space E r s} {W' : Space E m t} {V : Space E n 1} {a : AutChar E}
  {Y : G E (1 : n → ℤˣ) → ℂ}

omit [WeilData E] in
/-- Small roots: let `F` be a bounded function on the adelic unitary group of signs `t`, of rank
`card m`, that is spherical at the split place `w` of norm `q`. If the Hecke polynomial at `w`,
taken at a point `X` with `q ^ (card m + 1) * |X| ≤ 1`, kills `F`, then `F` is zero. -/
lemma eq_zero_of_heckePolyOp_eq_zero {F : G E t → ℂ} {w : FinPlace E} {X : ℂ} (hw : w.IsSplit)
    (hF_sph : F ∈ sphericalAt (finRightRep E t) w) (hF : heckePolyOp (finRightRep E t) hw X F = 0)
    (hX : w.q ^ (card m + 1) * ‖X‖ ≤ 1) (hF_bdd : BddAbove (.range fun g : G E t ↦ ‖F g‖)) :
    F = 0 := by
  -- The relation `hF` is a sum of translations, one for each subspace `U` of `𝔽_w ^ m`, and the
  -- term `U = ⊥` has coefficient one. The total weight of all terms is below two, so `‖F‖` is at
  -- most a combination of its translates of total weight below one.
  let cosetRep (U : Submodule (ResField w) (m → ResField w)) : G E t :=
    (1, ofSplitPlace hw (transposeGL (basicCosetRep U)))
  have h_rel (g : G E t) : ∑ U, heckePolyCoeff X U * F (g * cosetRep U) = 0 := by
    simpa [heckePolyOp_eq_sum hw hF_sph] using congrFun hF g
  have h_geom : (∑ j ∈ range (card m), w.q ^ j : ℝ) ≤ w.q ^ card m :=
    mod_cast (Nat.geomSum_lt w.one_lt_q fun _ ↦ mem_range.1).le
  have h_half : w.q ^ card m * ‖X‖ ≤ 1 / 2 := by
    have hq : (2 : ℝ) ≤ w.q := mod_cast w.one_lt_q
    rw [pow_succ', mul_assoc] at hX
    nlinarith [(by positivity : 0 ≤ w.q ^ card m * ‖X‖)]
  -- The `q`-binomial theorem at the point `-‖X‖` computes the total weight.
  have h_weight : ∑ U : Submodule (ResField w) (m → ResField w), ‖heckePolyCoeff X U‖ < 2 :=
    calc _ = ∏ j ∈ range (card m), (1 + w.q ^ j * ‖X‖) := by
          simpa [← Complex.ofReal_inj, heckePolyCoeff, card_ResField] using
            q_binomial_submodule m (ResField w) ⊤ (-‖X‖)
      _ ≤ exp (∑ j ∈ range (card m), w.q ^ j * ‖X‖) := prod_one_add_le_exp_sum _ (by bound)
      _ ≤ exp (1 / 2) := by grw [← sum_mul, h_geom, h_half]
      _ < 2 := (lt_log_iff_exp_lt two_pos).1 (by linarith [log_two_gt_d9])
  -- Isolate the term `U = ⊥` of the relation at `g / cosetRep ⊥`.
  have h_isolate (g : G E t) :
      2 * ‖F g‖ ≤ ∑ U, ‖heckePolyCoeff X U‖ * ‖F (g / cosetRep ⊥ * cosetRep U)‖ := by
    simpa [h_rel, two_mul, le_sub_iff_add_le] using
      norm_sum_le (univ.erase ⊥) fun U ↦ heckePolyCoeff X U * F (g / cosetRep ⊥ * cosetRep U)
  exact funext fun g ↦ norm_le_zero_iff.1 (maximum_principle hF_bdd (heckePolyCoeff X)
    (fun g U ↦ g / cosetRep ⊥ * cosetRep U) h_weight h_isolate g)

/-- The descent of a function `Y` on `U(T)(𝔸)` to `U(S)(𝔸)` by the datum `φ` is the integral of `Y`
against the theta kernel of `φ` over the adelic quotient of `U(T)`. -/
lemma lift_pairThetaKer_swap_apply {s' : n → ℤˣ} (S : Space E r s) (T : Space E n s')
    (a b : AutChar E) (φ : 𝒮 (S.hom T)) (Y : G E s' → ℂ) (g : G E s) :
    lift (pairThetaKer S T a b).swap φ Y g =
      ∫ h : G E s', θ (S.hom T) (pairWeil S T a b (g, h) φ) * Y h ∂T.quotMeasure :=
  rfl

/-- Let `D` be an adapted splitting of `W'` into `W` and hyperbolic planes: its adelic frames are
orthonormal at the infinite and integral at the finite places. If the datum `φ` on `Hom(W', V)` is
the vacuum at the places of `S`, then so is its slice `D.homSlice V 0 φ`, a datum on `Hom(W, V)`,
namely the zero term of `φ` along the isotropic frame. -/
lemma projOn_homSlice_zero (D : W'.Splitting W p) [IsBaseAdapted D] {S : Set (FinPlace E)}
    {φ : 𝒮 (W'.hom V)} (hφ : ((W'.hom V).projOn S) φ = φ) :
    projOn (W.hom V) S (D.homSlice V 0 φ) = D.homSlice V 0 φ := by
  have h_coord : finCoord (0 : n × p → 𝔸 E) = 0 := by simp [finCoord, funext_iff]
  simpa [hφ, slice_zero, homSlice, boxIndicator, h_coord] using
    ((isAdapted_homSource D V).omega_projOn_adelic_of_isMixedLaw isMixedLaw_slice 0 φ
      (S := S)).symm

/-- Let `D` split `W'` into `W` and `card p` hyperbolic planes, with adelic frames that are
orthonormal at the infinite and integral at the finite places (`IsBaseAdapted`). Suppose that the
integral of `Y` over the adelic quotient of `U(V)` against the theta kernel of the pair `W, V`,
twisted by `a (det h)`, is zero for every datum that is vacuum at `S` (`DescentsVanish`). Then for
such a datum `φ` on `Hom(W', V)` and every `g` in `U(W')(𝔸)`, the integral of `Y` against the zero
term of the kernel of `φ` is zero. -/
lemma DescentsVanish.integral_homSlice_eq_zero {S : Set (FinPlace E)}
    (h_vanish : DescentsVanish W V a S Y) (D : W'.Splitting W p) [IsBaseAdapted D]
    {φ : 𝒮 (W'.hom V)} (hφ : ((W'.hom V).projOn S) φ = φ) (g : G E t) :
    ∫ h : G E (1 : n → ℤˣ), θ (W.hom V)
      (D.homSlice V 0 (pairWeil W' V (a * upsilonU1 ^ card p) 1 (g, h) φ)) * Y h
      ∂V.quotMeasure = 0 := by
  -- Iwasawa: `g κ` is a unipotent element times a Levi element `(u, g₀)`, with `κ` in the maximal
  -- compact subgroup.
  obtain ⟨κ, hκ, u, -, -, c, z, g₀, h_iwasawa : g * κ = D.radicalElement c z * D.levi (u, g₀)⟩ :=
    D.iwasawa g (wt := 0)
  have h_factor (h : G E (1 : n → ℤˣ)) :
      (g, h) = (D.radicalElement c z, 1) * (D.levi (u, g₀), h) * (κ⁻¹, 1) := by simp [← h_iwasawa]
  -- The translate of `φ` by `κ⁻¹` and its slice at `0` are the vacuum at `S`.
  let φ' : 𝒮 (W'.hom V) := pairWeil W' V (a * upsilonU1 ^ card p) 1 (κ⁻¹, 1) φ
  have hφ' : projOn (W'.hom V) S φ' = φ' :=
    projOn_pairWeil hφ (κ⁻¹, 1) (by simp [mem_stdLevel_iff.1 hκ.2])
  have h_descent : ∫ h : G E (1 : n → ℤˣ),
      θ (W.hom V) (pairWeil W V a 1 (g₀, h) (D.homSlice V 0 φ')) * Y h ∂V.quotMeasure = 0 :=
    congrFun (h_vanish _ (projOn_homSlice_zero D hφ')) g₀
  -- On the slice at `0` the unipotent element acts trivially and the Levi element by a scalar
  -- `ν` times `pairWeil W V a 1 (g₀, h)`, so the integral is a multiple of the descent of `Y`
  -- to `W` at `g₀`.
  let ν : ℂ := (((1 : AutChar E).spaceChar (card n)).val u.det).val⁻¹ * √(ideleAbs u.det) ^ card n
  have h_slice (h : G E (1 : n → ℤˣ)) :
      D.homSlice V 0 (pairWeil W' V (a * upsilonU1 ^ card p) 1 (g, h) φ) =
        ν • pairWeil W V a 1 (g₀, h) (D.homSlice V 0 φ') := by
    simp only [h_factor h, map_mul, mul_apply_eq_comp, homSlice_radicalElement,
      homSlice_levi, Matrix.mul_zero, Matrix.zero_mul]
    simp [φ', ν]
  simp only [h_slice, map_smul, smul_eq_mul, mul_assoc, integral_const_mul, h_descent, mul_zero]

/-- Let `D` split one hyperbolic plane off `W'`, with isotropic vector `k`. The induced splitting
`D.homSource V` of `Hom(W', V)` has the adelic frame `kAdelic`, and `ϱ` is the action of
translations on data. The theta functional minus its zero term along that frame is, at `φ`, the
mean over `b` of `θ φ - θ (ϱ (kAdelic b) φ)`, so a bound `B` for these differences bounds it. -/
lemma norm_theta_sub_zeroTerm_le (D : W'.Splitting W Unit) {φ : 𝒮 (W'.hom V)} {B : ℝ}
    (h_diff : ∀ b : n × Unit → 𝔸 E, ‖θ (W'.hom V) φ -
      θ (W'.hom V) (ϱ (W'.hom V) ((D.homSource V).kAdelic *ᵥ b) φ)‖ ≤ B) :
    ‖(θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) φ‖ ≤ B := by
  have h_periodic : IsContPeriodic (New.ratVectors E (n × Unit))
      fun b ↦ φ ((D.homSource V).kAdelic *ᵥ b) := by
    simpa using (D.homSource V).isContPeriodic_along_k φ 0
  have h_mean : (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) φ =
      quotMean (New.ratVectors E (n × Unit)) fun b ↦ θ (W'.hom V) φ -
        θ (W'.hom V) (ϱ (W'.hom V) ((D.homSource V).kAdelic *ᵥ b) φ) := by
    simp [quotMean, integral_sub, zeroTerm_apply, h_periodic.integrable_out]
  simpa only [h_mean] using norm_quotMean_le _ h_diff

/-- Let `D` split one hyperbolic plane off `W'`, with isotropic vector `k`. The theta functional
minus its zero term along `k` is invariant under the translations by the rational maps
`z kᴴ J`, where `J` is the matrix of `W'`. -/
lemma theta_sub_zeroTerm_rho_ratMap (D : W'.Splitting W Unit) (z : Matrix n Unit E)
    (φ : 𝒮 (W'.hom V)) :
    (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm)
        (ϱ (W'.hom V) (matrixToVec (V.ratMap W' (z * D.kᴴ * W'.J))) φ) =
      (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) φ := by
  have h_theta : θ (W'.hom V) (ϱ (W'.hom V) (matrixToVec (V.ratMap W' (z * D.kᴴ * W'.J))) φ) =
      θ (W'.hom V) φ := by simp [← vecAtPoint_hom]
  -- The translation lies in the span of the isotropic frame of `Hom(W', V)`.
  have h_span : matrixToVec (V.ratMap W' (z * D.kᴴ * W'.J)) =
      (D.homSource V).kAdelic *ᵥ matrixToVec (V.dualFrame.1 * V.coordMatrix 1 z) := by
    rw [homSource_kAdelic, kronecker_mulVec_eq_matrixToVec]
    simp [Space.ratMap, W'.map_J, lCoord, kAdelic, coordMatrix, Matrix.mul_assoc]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, h_theta]
  rw [h_span, zeroTerm_rho_kAdelic]

omit [WeilData E] in
/-- Let `D` split one hyperbolic plane off `W'`, with isotropic vector `k`. The height of a point
`g` is the inverse of the first minimum, cut off at `1`, of the space moved by `g` (`W'.move g`).
For every point `g` there is a rational `γ` such that, if that height exceeds `2`, then `k` lies in
the lattice of the space moved by `γ g` and has length at most `2 / height g` there. -/
lemma exists_col_k_mem_latticeBall (D : W'.Splitting W Unit) (g : G E t) :
    ∃ γ : U W'.J, 2 < W'.height g → ∀ j : Unit,
      D.k.col j ∈ (W'.move (W'.ratEmbed γ * g)).latticeBall (2 / W'.height g) := by
  obtain h_low | h_high := le_or_gt (W'.height g) 2
  · exact ⟨1, fun h ↦ absurd h h_low.not_gt⟩
  -- By Witt's theorem a rational `γ` carries a short isotropic vector `ξ` at `g` to `k`.
  obtain ⟨ξ, hξ_ne, hξ_iso, hξ_short⟩ := W'.exists_short_isotropic h_high
  have hξ_inv : HasLeftInv ξ := .of_ne_zero fun h_col ↦ hξ_ne (ext_col fun () ↦ h_col)
  obtain ⟨γ, hγ⟩ : ∃ γ : U W'.J, (γ : Matrix m m E) * ξ = D.k :=
    W'.witt hξ_inv ⟨_, D.gram_lk⟩ (hξ_iso.trans D.gram_kk.symm)
  refine ⟨γ, fun _ j ↦ ?_⟩
  -- `γ` carries the lattice and the length at `g` to those at `γ g`.
  obtain ⟨h_mem, h_short⟩ := hξ_short j
  rw [← hγ]
  change (γ : Matrix m m E) *ᵥ ξ.col j ∈ _
  constructor
  · rw [← SetLike.mem_coe, baseLattice_move_ratEmbed_mul]
    exact Set.mem_image_of_mem _ h_mem
  · rwa [norm_archCoords_move_ratEmbed_mul_mulVec]

open _root_.GRHReadable.New.IsDualFamily in
/-- Let `D` split one hyperbolic plane off `W'`, with isotropic vector `k`, and let the columns `dⱼ`
of `d` be a basis of `V`. Let `θ₀` be the zero term of the theta functional `θ` along the isotropic
frame of `D.homSource V`, the splitting of `Hom(W', V)` induced by `D`, and let `ϱ` be the action by
translations on data. Then the mean of `(θ - θ₀) (ϱ u φ)` over the adelic points `u` of the span of
the maps `dⱼ ⟨k, ·⟩` (`rankOneMaps`), modulo the rational ones, is zero. -/
lemma subspaceMean_theta_sub_zeroTerm_eq_zero (D : W'.Splitting W Unit) {d : Matrix n n E}
    (hd : IsUnit d) (φ : 𝒮 (W'.hom V)) :
    (W'.hom V).subspaceMean (Submodule.span E (Set.range (W'.rankOneMaps d D.k).col))
      (fun u : n × m → 𝔸 E ↦
        (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) (ϱ (W'.hom V) u φ)) = 0 := by
  -- The span is that of the isotropic frame of `D.homSource V`; `θ₀` is the mean of `θ` along it.
  let D' : (W'.hom V).Splitting (W.hom V) (n × Unit) := D.homSource V
  let L : Submodule E (n × m → E) := .span E (.range D'.k.col)
  have h_frame : L = .span E (.range (W'.rankOneMaps V.J⁻¹ D.k).col) := rfl
  have h_mem (γ : n × m → E) :
      γ ∈ L ↔ ∃ z : Matrix n Unit E, matrixToVec (z * (D.kᴴ * W'.J)) = γ := by
    rw [h_frame]
    exact mem_span_rankOneMaps_iff (isUnit_nonsing_inv_iff.2 V.isUnit_J) γ
  have h_span : Submodule.span E (Set.range (W'.rankOneMaps d D.k).col) = L :=
    Submodule.ext fun γ ↦ (mem_span_rankOneMaps_iff hd γ).trans (h_mem γ).symm
  have h_sum (b : n × Unit → 𝔸 E) :
      ∑ i : n × Unit, b i • (W'.hom V).vecAtPoint (D'.k.col i) = D'.kAdelic *ᵥ b := by
    have h_col (i : n × Unit) : (W'.hom V).vecAtPoint (D'.k.col i) = D'.kAdelic.col i := rfl
    ext1 j
    simp [h_col, mulVec, dotProduct, mul_comm]
  have h_inv : ∀ γ ∈ L, ∀ f : 𝒮 (W'.hom V),
      (θ (W'.hom V) - θ (W.hom V) ∘L D'.zeroTerm) (ϱ (W'.hom V) ((W'.hom V).vecAtPoint γ) f) =
        (θ (W'.hom V) - θ (W.hom V) ∘L D'.zeroTerm) f := by
    intro γ hγ f
    obtain ⟨z, rfl⟩ := (h_mem γ).1 hγ
    rw [vecAtPoint_hom, ← Matrix.mul_assoc]
    exact theta_sub_zeroTerm_rho_ratMap D z f
  have h_int : Integrable (fun b : (n × Unit → 𝔸 E) ⧸ New.ratVectors E (n × Unit) ↦
      φ (D'.kAdelic *ᵥ b.out)) (Measure.addHaarMeasure ⊤) := by
    simpa using (D'.isContPeriodic_along_k φ 0).integrable_out
  have h_term (b : n × Unit → 𝔸 E) :
      (θ (W'.hom V) - θ (W.hom V) ∘L D'.zeroTerm) (ϱ (W'.hom V) (D'.kAdelic *ᵥ b) φ) =
        φ (D'.kAdelic *ᵥ b) - D'.zeroTerm φ 0 := by
    simp [zeroTerm_rho_kAdelic, theta_apply]
  have h_iso : ∀ γ ∈ L, ∀ η ∈ L, star γ ⬝ᵥ (W'.hom V).J *ᵥ η = 0 := by
    simpa only [h_frame] using isotropic_span_rankOneMaps (.inr D.gram_kk)
  rw [h_span, subspaceMean_span_range _ _ (isContPeriodic_ratPoints h_iso h_inv φ)]
  simp only [h_sum, h_term]
  rw [quotMean, integral_sub h_int (integrable_const _), zeroTerm_apply]
  simp [quotMean]

/-- Let `D` split one hyperbolic plane off `W'`, and let `φ = v_P ⊗ Ψ ⊗ vac` be the datum made of
the Fock vector of a polynomial `P`, a function `Ψ` that is Schwartz–Bruhat at a set `A` of finite
places disjoint from its conjugate, and the vacuum at the other places. Twist the theta kernel by
`χ (det h)`, for any automorphic character `χ` of `U(1)`. After a rational translation `γ` of
`g ∈ U(W')(𝔸)`, the kernel of `φ` minus its zero term along the isotropic frame is bounded
uniformly in `g` and in `h ∈ U(V)(𝔸)`. -/
lemma exists_norm_theta_sub_zeroTerm_le (D : W'.Splitting W Unit) (χ : AutChar E)
    {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × m) ℂ) (Ψ : (n × m → 𝔸f E) → ℂ)
    [IsSchwartzBruhat A Ψ] :
    ∃ K : ℝ, ∀ g : G E t, ∃ γ ∈ W'.Γ, ∀ h : G E (1 : n → ℤˣ),
      ‖(θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) (pairWeil W' V χ 1 (γ * g, h)
        (integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
          (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))))‖ ≤ K := by
  -- The functional `ℓ = θ - θ₀` grows like a power of the height of `g`. Where that height exceeds
  -- two, `D.k` is short after a rational translation, and the decay cancels the growth. The
  -- estimate `exists_norm_pairWeil_schrodingerOp_mul_pow_le` treats small and large heights
  -- together.
  let ℓ : 𝒮 (W'.hom V) →L[ℂ] ℂ := θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm
  let v : fockSpace (realSigns E (homSigns t 1)) := polyVector (realSigns E (homSigns t 1)) P
  obtain ⟨C, i, h_growth⟩ := (pairThetaKer W' V χ 1).swap.moderate_growth
  obtain ⟨c, h_basis⟩ := V.exists_short_basis_matrix
  obtain ⟨C', h_decay⟩ := exists_norm_pairWeil_schrodingerOp_mul_pow_le (S := W') (T := V) (p := n)
    (q := Unit) χ 1
    hA (Ψ := Ψ) vacElem_mem_finitePart 0 i (C + C) c
  refine ⟨C' * (fockMoment i v).toReal, fun g ↦ ?_⟩
  obtain ⟨γ, h_frame⟩ := exists_col_k_mem_latticeBall D g
  refine ⟨W'.ratEmbed γ, ⟨γ, rfl⟩, fun h ↦ ?_⟩
  set g' : G E t := W'.ratEmbed γ * g
  -- `γ` is rational, so the kernel at `g' = γ g` is the kernel at `g`.
  have h_growth' (φ : 𝒮 (W'.hom V)) : ‖θ (W'.hom V) (pairWeil W' V χ 1 (g', h) φ)‖ ≤
      C * ‖φ‖ * (V.height h * W'.height g) ^ i :=
    (congrArg norm ((pairThetaKer W' V χ 1).theta_rat_mul _ ⟨γ, rfl⟩ g)).trans_le (h_growth h g φ)
  have h_norm (φ : 𝒮 (W'.hom V)) :
      ‖ℓ (pairWeil W' V χ 1 (g', h) φ)‖ ≤ (C + C) * ‖φ‖ * (V.height h * W'.height g) ^ i := by
    refine norm_theta_sub_zeroTerm_le D fun b ↦ ?_
    grw [rho_pairWeil, norm_sub_le, h_growth', h_growth']
    simp [add_mul, Heisenberg.Rep.norm_map]
  -- `d` is a basis of `V` in the lattice at `h`, of bounded lengths.
  obtain ⟨d, hd⟩ := h_basis h
  have h_pair (h_high : 2 < W'.height g) : IsShortPair g' h ℓ Ψ d.val D.k (c * V.height h)
      (2 / W'.height g) (c * V.height h * (2 / W'.height g)) :=
    { short_target := hd
      short_source := h_frame h_high
      mul_le := le_rfl
      isotropic := .inr D.gram_kk
      invariant := theta_sub_zeroTerm_rho_ratMap D
      ne_zero_or_mean_eq_zero := .inr (subspaceMean_theta_sub_zeroTerm_eq_zero D d.isUnit) }
  have h_est : ‖ℓ (pairWeil W' V χ 1 (g', h)
        (integrated (W'.hom V) v (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))))‖ * W'.height
          g ^ 0 ≤
      C' * (fockMoment (0 + i) v).toReal * V.height h ^ (0 + 2 * i) :=
    h_decay v g' h ℓ (V.height h) (W'.height g) (fockMoment_polyVector_ne_top _ P)
      (one_le_height ..) (W'.height_pos g) h_norm fun h_high ↦ ⟨_, _, _, _, h_pair h_high⟩
  -- The height on the definite space `V` is one.
  have h_height : V.height h = 1 := by rw [height, firstMinimum_move_eq_one (by simp), inv_one]
  simpa only [h_height, pow_zero, one_pow, mul_one, zero_add] using h_est

/-- Let `D` be an adapted splitting of `W'` into `W` and one hyperbolic plane, and let `A` be a set
of finite places disjoint from its conjugate. If the descents of the automorphic function `Y` to
`W`, twisted by the character `a`, vanish for the data that are the vacuum off `A` and its
conjugate, then the descent of `Y` to `W'` by a datum `v_P ⊗ Ψ ⊗ vac` is bounded. This datum is the
vacuum `vacElem`, acted on by the function `Ψ`, Schwartz–Bruhat at `A` (`schrodingerOp`), and by the
Fock vector `v_P` of the polynomial `P` (`integrated`). -/
lemma DescentsVanish.bddAbove_lift {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (h_vanish : DescentsVanish W V a A.conjClosureᶜ Y) (hY : V.IsAutomorphic Y)
    (D : W'.Splitting W Unit) [IsBaseAdapted D]
    (P : MvPolynomial (NumberField.InfinitePlace E × n × m) ℂ) (Ψ : (n × m → 𝔸f E) → ℂ)
    [IsSchwartzBruhat A Ψ] :
    BddAbove (.range fun g : G E t ↦ ‖lift (pairThetaKer W' V (a * upsilonU1) 1).swap
      (integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
        (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))) Y g‖) := by
  set Θ : ThetaKernel (𝒮 (W'.hom V)) V W' := (pairThetaKer W' V (a * upsilonU1) 1).swap
  set φ : 𝒮 (W'.hom V) := integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
    (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))
  have hφ : projOn (W'.hom V) A.conjClosureᶜ φ = φ := by
    rw [projOn_integrated, projOn_schrodingerOp_vacElem _ disjoint_compl_right]
  let ℓ : 𝒮 (W'.hom V) →L[ℂ] ℂ := θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm
  obtain ⟨K, hK⟩ := exists_norm_theta_sub_zeroTerm_le D (a * upsilonU1) hA P Ψ
  have hY_rapid : Y ∈ V.rapidFunctions := hY.mem_rapidFunctions fun _ _ ↦ rfl
  obtain ⟨B, hB⟩ := hY_rapid.2.bounded
  refine ⟨K * B * V.quotMeasure.real .univ, Set.forall_mem_range.2 fun g ↦ ?_⟩
  obtain ⟨γ, hγ, h_rest⟩ := hK g
  let F (h : G E (1 : n → ℤˣ)) : ℂ := ℓ (pairWeil W' V (a * upsilonU1) 1 (γ * g, h) φ) * Y h
  have hF_bound : ∀ᵐ h ∂V.quotMeasure, ‖F h‖ ≤ K * B :=
    .of_forall fun h ↦ norm_mul_le_of_le (h_rest h) (hB h)
  have hF_int : Integrable F V.quotMeasure :=
    .of_bound (Continuous.mul (by fun_prop) hY.continuous).aestronglyMeasurable _ hF_bound
  -- The zero term `θ₀` contributes nothing to the descent at `γ g`.
  have h_zero : ∫ h : G E (1 : n → ℤˣ), θ (W.hom V) ((D.homSource V).zeroTerm
      (pairWeil W' V (a * upsilonU1) 1 (γ * g, h) φ)) * Y h ∂V.quotMeasure = 0 := by
    simpa only [homSlice_zero, Fintype.card_unit, pow_one] using
      h_vanish.integral_homSlice_eq_zero D hφ (γ * g)
  have h_theta_int : Integrable
      (fun h ↦ θ (W'.hom V) (pairWeil W' V (a * upsilonU1) 1 (γ * g, h) φ) * Y h) V.quotMeasure :=
    Θ.integrable_theta_mul hY_rapid φ (γ * g)
  -- So we may replace `g` by `γ g` and `θ` by `θ - θ₀` in the descent.
  have h_eq : lift Θ φ Y g = ∫ h, F h ∂V.quotMeasure := by
    rw [← Θ.fixesLeft_lift γ hγ g, lift_pairThetaKer_swap_apply, ← sub_eq_zero,
      ← integral_sub h_theta_int hF_int, ← h_zero]
    simp [F, ℓ, sub_mul]
  simpa only [h_eq] using norm_integral_le_of_norm_le_const hF_bound

/-- The value `χ.frobValue m w`, which is `q ^ (card m / 2)` times the value at a uniformiser at
`w` of the Hecke character of `χ` for rank `card m`, has modulus `√q ^ card m`. -/
lemma norm_frobValue (χ : AutChar E) (m : Type) [Fintype m] (w : FinPlace E) :
    ‖χ.frobValue m w‖ = √w.q ^ card m := by
  simp [AutChar.frobValue, abs_of_nonneg]

/-- The product `∏_{i<k} (1 - q^i X)` is not zero if `1 < q` and `q^k |X| ≤ 1`. -/
lemma qPochhammer_ne_zero {q k : ℕ} {X : ℂ} (hq : 1 < q) (hX : q ^ k * ‖X‖ ≤ 1) :
    qPochhammer q k X ≠ 0 := by
  refine prod_ne_zero_iff.2 fun i hi h_zero ↦ ?_
  -- A vanishing factor gives `q^i |X| = 1` with `i < k`, so `1 < q^k |X|`.
  have h_one : (q : ℝ) ^ i * ‖X‖ = 1 := by simpa using congrArg norm (sub_eq_zero.1 h_zero).symm
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.2 fun hX_zero ↦ by simp [hX_zero] at h_one
  have h_lt : (q : ℝ) ^ i < q ^ k := pow_lt_pow_right₀ (mod_cast hq) (mem_range.1 hi)
  linarith [mul_lt_mul_of_pos_right h_lt hX_pos]

/-- Let the automorphic function `Y` be spherical at the split place `w` and killed by the Hecke
polynomial at `X`. Let the base change of `χ` be unramified and the datum `φ` vacuum at `star w`.
Let `W'` have rank `card m` and `V` rank `card m + k`. If `|X|` is at most `q^(-k - card m/2)` and
`q^(-card m - 1 - k/2)`, and the descent of `Y` to `W'` by `φ` (`lift` by the theta kernel
`pairThetaKer` twisted by `χ`) is bounded, then that descent is zero. -/
lemma lift_eq_zero_of_heckePolyOp_eq_zero (hY : V.IsAutomorphic Y) {w : FinPlace E}
    (hw : w.IsSplit) {χ : AutChar E} (hχ : CharUnramifiedAt χ.baseChange.finPart (star w))
    (hY_sph : Y ∈ sphericalAt (finRightRep E 1) w) {X : ℂ}
    (hY_hecke : heckePolyOp (finRightRep E 1) hw X Y = 0) {φ : 𝒮 (W'.hom V)}
    (hφ : projOn (W'.hom V) {star w} φ = φ) {k : ℕ} (hk : card n = card m + k)
    (hX_factor : √w.q ^ (card m + 2 * k) * ‖X‖ ≤ 1)
    (hX_root : √w.q ^ (2 * (card m + 1) + k) * ‖X‖ ≤ 1)
    (h_bdd : BddAbove (.range fun g : G E t ↦ ‖lift (pairThetaKer W' V χ 1).swap φ Y g‖)) :
    lift (pairThetaKer W' V χ 1).swap φ Y = 0 := by
  -- The descent `F` is spherical at `w` and inherits a Hecke equation at `X'`, up to a product.
  obtain ⟨hF_sph, h_transfer⟩ := lift_swap_heckePolyOp hk hw hχ
    (by simp [CharUnramifiedAt] : CharUnramifiedAt (1 : AutChar E).baseChange.finPart (star w)) hφ
    (hY.mem_rapidFunctions fun _ _ ↦ rfl) hY_sph
  set F : G E t → ℂ := lift (pairThetaKer W' V χ 1).swap φ Y
  set X₀ : ℂ := χ.frobValue m (star w) * X with hX₀
  set X' : ℂ := w.q ^ k * χ.frobValue m (star w) / AutChar.frobValue 1 n (star w) * X with hX'
  have h_hecke : qPochhammer w.q k X₀ • heckePolyOp (finRightRep E t) hw X' F = 0 := by
    rw [← h_transfer, hY_hecke]
    simp [lift, funext_iff]
  -- Both size conditions are written in powers of `√q`.
  have h_sqrt (j : ℕ) : (w.q : ℝ) ^ j = √w.q ^ (2 * j) := by simp [pow_mul]
  have h_sqrt_pos : 0 < √(w.q : ℝ) := sqrt_pos.2 (mod_cast w.one_lt_q.le)
  have h_norm₀ : ‖X₀‖ = √w.q ^ card m * ‖X‖ := by simp [hX₀, norm_frobValue]
  have h_norm' : ‖X'‖ = √w.q ^ k * ‖X‖ := by
    have h_ratio : √(w.q : ℝ) ^ (2 * k) * √w.q ^ card m / √w.q ^ (card m + k) = √w.q ^ k := by
      field
    simp [hX', norm_frobValue, h_sqrt, hk, h_ratio]
  have h_factor : qPochhammer w.q k X₀ ≠ 0 := qPochhammer_ne_zero w.one_lt_q <| by
    rwa [h_norm₀, h_sqrt, ← mul_assoc, ← pow_add, add_comm]
  have h_small : w.q ^ (card m + 1) * ‖X'‖ ≤ 1 := by
    rwa [h_norm', h_sqrt, ← mul_assoc, ← pow_add]
  exact eq_zero_of_heckePolyOp_eq_zero hw hF_sph
    ((smul_eq_zero.1 h_hecke).resolve_left h_factor) h_small h_bdd

/-- With no plane to split off, the zero term is the whole kernel: if `W'` splits over `W` along an
empty frame and the descents of `Y` to `W` vanish, then so do those to `W'`. -/
lemma DescentsVanish.of_isEmpty {S : Set (FinPlace E)} (h_vanish : DescentsVanish W V a S Y)
    (D : W'.Splitting W p) [IsBaseAdapted D] [IsEmpty p] : DescentsVanish W' V a S Y := by
  refine fun φ hφ ↦ funext fun g ↦ ?_
  have h_whole (ψ : 𝒮 (W'.hom V)) : θ (W.hom V) (D.homSlice V 0 ψ) = θ (W'.hom V) ψ := by
    simp [univ_eq_empty, mulVec_eq_sum, homSlice, zeroTerm_apply]
  simpa only [lift_pairThetaKer_swap_apply, h_whole, Fintype.card_eq_zero, pow_zero, mul_one,
    Pi.zero_apply] using h_vanish.integral_homSlice_eq_zero D hφ g

/-- Let `Σ` consist of the places of `A` and their conjugates, and let the descents of the
automorphic function `Y` to `W`, twisted by the character `a`, by data that are vacuum off `Σ`
vanish. Let `w` be a split place off `Σ` with the base change of `a` unramified at `star w`. Let `Y`
be spherical at `w` and killed by the Hecke polynomial at a point `X` of modulus
`q^(1 - t' - r'/2)`, where `r'` is the rank of `W` and `r' + t'` that of `V`. If `W'` is `W` plus
`l = card p` hyperbolic planes and `r' + 2 l + 3 < t'`, then the descents of `Y` to `W'` twisted by
`a * upsilonU1 ^ l` vanish, with `upsilonU1` the restriction of the character `υ` of the Weil data
to norm-one ideles. -/
lemma descentsVanish_add_planes {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (h_vanish : DescentsVanish W V a A.conjClosureᶜ Y) (D : W'.Splitting W p) [IsBaseAdapted D]
    (hY : V.IsAutomorphic Y) {w : FinPlace E} (hw : w.IsSplit) (hw_off : w ∉ A.conjClosure)
    (ha : CharUnramifiedAt a.baseChange.finPart (star w))
    (hY_sph : Y ∈ sphericalAt (finRightRep E 1) w) {X : ℂ}
    (hX : ‖X‖ = (√w.q ^ card r * w.q ^ (card n - card r - 1))⁻¹)
    (hY_hecke : heckePolyOp (finRightRep E 1) hw X Y = 0)
    (h_rank : 2 * card r + 2 * card p + 3 < card n) :
    DescentsVanish W' V (a * upsilonU1 ^ card p) A.conjClosureᶜ Y := by
  induction' hl : card p with l ih generalizing m p
  · rw [card_eq_zero_iff] at hl
    simpa using h_vanish.of_isEmpty D
  -- It is enough to treat the data `φ = v_P ⊗ Ψ ⊗ vac`.
  refine .of_schrodingerOp hA hY fun P Ψ _ ↦ ?_
  set χ : AutChar E := a * upsilonU1 ^ (l + 1) with hχ_eq
  set φ : 𝒮 (W'.hom V) := integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
    (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))
  -- The descent is bounded: split off one plane, and use the induction hypothesis for the rest.
  have h_bdd : BddAbove (.range fun g : G E t ↦ ‖lift (pairThetaKer W' V χ 1).swap φ Y g‖) := by
    obtain ⟨D', hD', -⟩ := exists_isBaseAdapted_comp_removePlanes D
      (equivOfCardEq (by simp [hl, add_comm] : card (Unit ⊕ Fin l) = card p))
    have h_below : DescentsVanish (hyperbolicSum (Fin l) W) V (a * upsilonU1 ^ l) A.conjClosureᶜ
      Y :=
      ih (removePlanes (Fin l) W) (by grind [Fintype.card_fin]) (Fintype.card_fin l)
    simpa only [mul_assoc, ← pow_succ] using h_below.bddAbove_lift hA hY D' P Ψ
  have hχ : CharUnramifiedAt χ.baseChange.finPart (star w) := fun u hu ↦ by
    simp [hχ_eq, ha u hu, charUnramifiedAt_upsilon _ u hu]
  have hφ : projOn (W'.hom V) {star w} φ = φ := by
    rw [projOn_integrated, projOn_schrodingerOp_vacElem _ (by simpa [or_comm] using hw_off)]
  have h_card : card m = card r + 2 * (l + 1) := by rw [D.card_eq, hl]
  -- Here `|X|⁻¹ = √q ^ d` with `d = r' + 2 (t' - 1)`, and both exponents needed are at most `d`.
  have h_one_le : 1 ≤ √(w.q : ℝ) := one_le_sqrt.2 (mod_cast w.one_lt_q.le)
  have h_size {j : ℕ} (hj : j ≤ card r + 2 * (card n - card r - 1)) : √w.q ^ j * ‖X‖ ≤ 1 := by
    have h_norm : ‖X‖ = (√w.q ^ (card r + 2 * (card n - card r - 1)))⁻¹ := by
      rw [hX, pow_add, pow_mul, sq_sqrt (Nat.cast_nonneg _)]
    rw [h_norm, mul_inv_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ h_one_le hj
  obtain ⟨k, hk⟩ : ∃ k : ℕ, card n = card m + k := Nat.exists_eq_add_of_le (by omega)
  -- So both size conditions of `lift_eq_zero_of_heckePolyOp_eq_zero` hold.
  exact lift_eq_zero_of_heckePolyOp_eq_zero hY hw hχ hY_sph hY_hecke hφ hk (h_size (by omega))
    (h_size (by omega)) h_bdd

end New.SiegelWeil
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.FalseLifts.PeriodsOfFalseLifts
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.ThetaKernel end GRHReadable.New.ThetaKernel
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The tower of descents and the periods of false lifts

This file applies the inductive step of `New.OneLift.FalseLifts.HyperbolicPlaneStep` to false lifts
`Ξ` on a definite space `I_n`. Such a `Ξ` is killed by the descent `O.normalizedDescent` to `W`, by
the hyperplane sums at the chosen places, and by one Hecke polynomial. The file builds the tower of
vanishing descents to `W ⊕ ℍ^N` and deduces that the periods of `Ξ` over the block `I_l` of
`I_n = I_N ⊕ I_l` vanish, written as class sums. Here `O` is a descent pair `(W, I_n)`
(`New.DescentPair`) of ranks `r < n`. It carries two finite families of finite places, the chosen
places `O.chosenPlace` and the twist places `O.twistPlace`, which together form the level
`O.places`, and a character `O.tamePart w` of each residue field; the results on the tower and on
periods assume `2 r + 2 N + 3 < n`.

## Main definitions and results

* `New.Rows.stdClassSum_gramForm_eq_zero`: Periods of false lifts vanish, as class sums.

## The steps of the argument

* The bottom of the tower: `New.Rows.lift_polyVector_blockDatum_eq_zero` passes from the harmonic
  polynomial to all polynomials, and `New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate`
  passes from the block datum to all data.
* The tower `New.Rows.descentsVanish_hyperbolicSum`: all descents of the coefficients of `Ξ` to
  `W ⊕ ℍ^N` vanish, for data that are the vacuum off the places of the level.
* From descents to periods, for `I_n = I_N ⊕ I_l`:
  `New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero` absorbs the kernel of `W` and applies
  `New.SiegelWeil.integral_blockEmb_eq_zero_of_descentsVanish`, which takes a Fourier coefficient
  and varies the datum.
* The theorem `New.Rows.stdClassSum_gramForm_eq_zero` writes the periods over the block `I_l` as
  class sums `New.stdClassSum`. `New.Rows.stdClassSum_gramForm_eq_zero_of_rank_one` is the case of
  false lifts from a line; that of false lifts on `V_j` is in
  `New.OneLift.ComparisonOperator.GluingMaps`.
* Two uses: `New.Rows.stdClassSum_period_eq_zero` for point forms, and
  `New.Rows.DividedSplitting.stdClassSum_inner_productForm_eq_zero` for the product forms
  `New.Rows.DividedSplitting.productForm` of the kernel vectors.

Notions from other files:
* `New.pairWeil`: the Weil representation of U(W) × U(V) on the data space 𝒮(Hom(W, V)), twisted by
  two characters of U(1); `New.Space.θ` is the theta functional on that space.
* `New.Space.projOn`: the projection whose fixed vectors are the data that are the vacuum at the
  places of a set `S` and their conjugates. For `S` the complement of the places of the level and
  their conjugates, these are the test vectors.
* `New.heckePolyOp`: the operator ∑ (−X)^i q^(i choose 2) T_{w,i}, q the order of the residue field
  at w; `New.sphericalAt π w` is the space of vectors spherical at w.
* `New.algFormCoeff`: the matrix coefficient `g ↦ L (ρ(g_∞⁻¹) φ(g_f))` of a form `φ` at a functional
  `L`, with `ρ` the representation `New.conjWeylRep` on the vectors `New.WeylIndex n κ → ℂ` and `L`
  often `New.gramForm ζ`, the invariant inner product with `ζ`.
* `New.SiegelWeil.descentsVanish_add_planes`: vanishing of descents passes from `W` to `W` plus
  hyperbolic planes for `Y` killed by a Hecke polynomial at a small point.

## Relation to the literature

Let V=V₁⊕V₂ with V₁ of small rank, and take a form on a definite U(V) that is killed by theta
descent, by the hyperplane sums at the chosen places (as good forms are), and by a Hecke polynomial
at one split place at the smallest root of lifts. Then it has zero theta periods over U(V₂), so the
forms built from these kernels are orthogonal to it. It is known that vanishing of lifts in a theta
tower kills theta periods on a subgroup. Related work: C. Wu, Poles of Eisenstein series and theta
lifts for unitary groups, arXiv 2104.11954, 2021; Ginzburg–Jiang–Soudry, Poles of L-functions and
theta liftings for orthogonal groups, 2009; Jiang–Wu, On (χ,b)-factors of cuspidal automorphic
representations of unitary groups I, 2016; Rallis, On the Howe duality conjecture, 1984.
-/

section MemberOrthogonality

namespace New.Rows

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Sum _root_.Fintype _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space _root_.GRHReadable.New.DescentPair _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Gf _root_.GRHReadable.New.G _root_.GRHReadable.New.ThetaKernel _root_.GRHReadable.New.AutChar _root_.Prod

variable {E r n N ι l : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [WeilData E]
  {O : DescentPair E r n}

/-- Let `O` be a descent pair `(W, I_n)` that fits the parameter `l₀` on `W`, and let the descent
`O.normalizedDescent` to `W` kill the form `Ξ` on `I_n`. Then the descent to `W`, twisted by the
character `O.charW`, of the conjugate matrix coefficient (`algFormCoeff`) of `Ξ` at the highest
vector vanishes for every datum `v_P ⊗ O.blockDatum`, where `v_P` is the Fock vector of a polynomial
`P` and `O.blockDatum` is the finite datum of the pair. -/
lemma lift_polyVector_blockDatum_eq_zero {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]
    (h_fits : O.FitsParams l₀) {Ξ : O.FormV} (h_theta : O.normalizedDescent Ξ = 0)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) :
    lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
      (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
        O.blockDatum.val)
      (star (algFormCoeff 1 (gramForm (highestVector O.columnCount O.paramV)) Ξ.val)) = 0 := by
  let y : G E 1 → ℂ := star (ofAlgForm O.paramV 1 Ξ.val)
  let φ : 𝒮 (O.W.hom (stdSpace E n)) := integrated (O.W.hom (stdSpace E n))
    (polyVector (realSigns E (homSigns O.signs 1)) P) O.blockDatum.val
  -- `O.normalizedDescent Ξ` is a nonzero multiple of the conjugate of the descent `F` by the
  -- harmonic datum.
  let F : G E O.signs → ℂ :=
    lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV)) y
  have h_harmonic : F = 0 := by
    rw [normalizedDescent_eq_smul_star_lift_swap, smul_eq_zero, star_eq_zero] at h_theta
    exact h_theta.resolve_left (by simp [-card_pi])
  -- The descent by `φ` is `F` convolved with a test function `α` on the real points of `U(W)`.
  obtain ⟨α, hα⟩ := h_fits.isEdge.swapped.lift_isForm_and_eq_realConv _ ⟨P, rfl⟩
  obtain ⟨-, h_conv : lift O.pairThetaKernel.swap φ y = realConv α F⟩ :=
    hα O.pairThetaKernel.swap (f := O.blockDatum.val)
      (by simp [pairWeil_integrated O.W (stdSpace E n) O.charW O.charV])
      (isForm_ofAlgForm O.isHCParam_paramV Ξ.val).conj
  have h_poly : lift (pairThetaKer O.W (stdSpace E n) O.charW O.charV).swap φ y = 0 := by
    simp [h_conv, h_harmonic, realConv, funext_iff]
  -- The character `O.charV` only multiplies the descent by a character of `det g`.
  change lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap φ y = 0
  funext g
  simpa [lift_pairThetaKer_swap_apply, pairWeil_apply, mul_left_comm _ _⁻¹, mul_assoc,
    integral_const_mul] using congrFun h_poly g

open scoped _root_.Classical in
/-- Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n`,
compatibly with the weights of `O` (`O.FitsParams`), and let the residue characters
`χ_v = O.tamePart v` be nontrivial at the twist places. Let the algebraic form `Ξ` on `U(I_n)` be
killed by
* each product over the chosen places `v` of the sums `∑ χ_v(det s)⁻¹ s` over the invertible
  `s = 1 + u λ_v`, for rows `λ_v` that are not all zero,
* the theta descent `O.normalizedDescent` to `W`,
* the Hecke polynomial at the number `O.liftHeckeRoot w`, for a split place `w` of norm `q` off the
  level.

If `2 card r + 2 card N + 3 < card n`, then the theta descents to `W ⊕ ℍ^N` of the conjugate matrix
coefficient of `Ξ` at any vector `ζ` vanish, for all data of the Weil representation that are the
vacuum at the finite places other than those of the level and their conjugates
(`DescentsVanish`). -/
lemma descentsVanish_hyperbolicSum_oai {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]
    (h_fits : O.FitsParams l₀) (h_ramified : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    {Ξ : O.FormV} (h_hyperplane : O.HyperplaneSumsAnnihilate Ξ)
    (h_theta : O.normalizedDescent Ξ = 0) {w : FinPlace E} {hw : star w ≠ w}
    {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ζ : WeylIndex n O.columnCount → ℂ) :
    DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N)
      O.places.conjClosureᶜ (star (algFormCoeff 1 (gramForm ζ) Ξ.val)) := by
  let y (ζ : WeylIndex n O.columnCount → ℂ) : G E 1 → ℂ := star (algFormCoeff 1 (gramForm ζ) Ξ.val)
  have hy (ζ : WeylIndex n O.columnCount → ℂ) : (stdSpace E n).IsAutomorphic (y ζ) :=
    isAutomorphic_star_algFormCoeff _ Ξ
  let ζ₀ : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  -- First take the highest vector `ζ₀`. The descents to `W` vanish, and
  -- `descentsVanish_add_planes` applies at `w`, to the conjugate of the point `O.liftHeckeRoot w`.
  have h_bottom : DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ (y ζ₀) :=
    descentsVanish_of_hyperplaneSumsAnnihilate _ h_ramified h_hyperplane
      (lift_polyVector_blockDatum_eq_zero h_fits h_theta)
  have h_disj : O.places.IsConjDisjoint := by grind [O.apart.star_ne]
  have h_sph : y ζ₀ ∈ sphericalAt (finRightRep E 1) w := by
    have h_fix (k : ↥(stdLevel E n ⊓ supportedOn n {w})) :
        algFormRep O.columnCount O.detExp k Ξ.val = Ξ.val := by
      simpa using mem_levelSpace.1 (Ξ.mem_sphericalAt hw_off) k
    simp [y, funext_iff, ← algFormCoeff_algFormRep, h_fix]
  have h_norm : ‖conj (O.liftHeckeRoot w)‖ = (√w.q ^ card r * w.q ^ (card n - card r - 1))⁻¹ := by
    simp [liftHeckeRoot, frobValue]
  have hy_hecke : heckePolyOp (finRightRep E 1) hw (conj (O.liftHeckeRoot w)) (y ζ₀) = 0 := by
    -- The conjugate coefficient is a conjugate-linear equivariant map `L` on forms.
    let L : AlgForm (E := E) n O.columnCount O.detExp →ₗ⋆[ℂ] G E 1 → ℂ :=
      (starLinearEquiv ℂ).toLinearMap ∘ₛₗ algFormCoeff 1 (gramForm ζ₀)
    calc _ = L (heckePolyOp (algFormRep O.columnCount O.detExp) hw (O.liftHeckeRoot w) Ξ.val) :=
        (map_heckePolyOp L _ (by simp [L, funext_iff, algFormCoeff_algFormRep])).symm
      _ = L 0 := congrArg L (congrArg Subtype.val h_hecke)
      _ = 0 := map_zero L
  have h_top : DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N)
      O.places.conjClosureᶜ (y ζ₀) :=
    descentsVanish_add_planes h_disj h_bottom (removePlanes N O.W) (hy ζ₀) hw hw_off
      (HasWeight.charUnramifiedAt rfl rfl) h_sph h_norm hy_hecke h_rank
  -- For real `x` the translate of `y ζ₀` by `x` is the coefficient at `x ζ₀`, and these vectors
  -- span.
  refine fun φ hφ ↦ funext fun g ↦ ?_
  let coeff : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] (stdSpace E n).rapidFunctions.toSubmodule :=
    { toFun ζ := ⟨y ζ, (hy ζ).mem_rapidFunctions fun _ _ ↦ rfl⟩
      map_add' := by simp [y, algFormCoeff, funext_iff]
      map_smul' := by simp [y, algFormCoeff, funext_iff] }
  let Θ : ThetaKernel (𝒮 ((hyperbolicSum N O.W).hom (stdSpace E n))) (stdSpace E n)
    (hyperbolicSum N O.W) :=
    (pairThetaKer (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N) 1).swap
  let descent : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ := .proj g ∘ₗ Θ.liftBilin φ ∘ₗ coeff
  suffices h_descent : descent = 0 from LinearMap.congr_fun h_descent ζ
  refine eq_zero_of_forall_map_translate_highestVector_eq_zero O.isHCParam_paramV.injective
    O.detExp descent fun x ↦ ?_
  have h_translate : y (conjWeylRep O.columnCount O.detExp x ζ₀) = fun h ↦ y ζ₀ (h * (x, 1)) := by
    simp [funext_iff, y, algFormCoeff_apply, ← gramForm_conjWeylRep (e := O.detExp) x ζ₀]
  change lift Θ φ (y (conjWeylRep O.columnCount O.detExp x ζ₀)) g = 0
  rw [h_translate]
  exact congrFun (h_top.comp_mul_right (hy ζ₀) (by simp) φ hφ) g

open _root_.NumberField (InfinitePlace RingOfIntegers)

end New.Rows

end MemberOrthogonality
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Rows.descentsVanish_hyperbolicSum_oai := @GRHReadable.New.Rows.descentsVanish_hyperbolicSum_oai
