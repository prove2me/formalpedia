-- Prove2me | solution 1 for GRHReadable.New.Data.exists_columnLineKernel_eq
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:17:36.081921+00:00
-- url     : https://prove2.me/submissions/6859e7d0-a49d-456f-926f-ce76801eb0a2

import Mathlib
import Definitions.hex_3b.hex_d7.Def_GRHReadableT180
import Definitions.hex_68.hex_58.Def_GRHReadableT184

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Flip
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flipping a dual pair by adjoints: Weil actions and theta kernels modulo ideals

For hermitian spaces `V`, `W`, the Weil representation on the data space of `Hom(V, W)` gives the
action `New.pairWeil V W` of the two unitary groups and the theta kernel `New.pairTheta V W`.
Taking adjoints identifies this pair with the pair `(W, V⁻)`, where `V⁻ = New.Seesaw.flipSpace V`
has the signs opposite to those of `V`. This file gives the effect of the adjoint on Weil actions,
on theta kernels and on the polynomial vectors of the Fock model (`New.flipPoly`). For theta
kernels `New.modKernel` built from functions on matrices modulo an ideal `𝔪`, the flip is expressed
by a finite Fourier transform.

## Main definitions and results

* `New.flipCoords`: the adjoint, twisted by the idele `New.flipIdele`, as a change of coordinates
  `New.CoordChange`; it depends on a unit `c` of `Ô` with `c̄ c = -1`. `New.Seesaw.flipSpace` is the
  opposite space `V⁻`.
* `New.flipCoords_map_pairWeil`, `New.exists_theta_flipCoords_map_eq_mul`,
  `New.flipCoords_map_schrodingerOp`: it intertwines the actions of the pairs once the characters
  are changed, keeps the theta functional up to a number of modulus one, and moves a datum to the
  conjugate places.
* `New.exists_pairTheta_flip`: the resulting identity of theta kernels, after a change of point.
* `New.Modulus.exists_modKernel_flip`: a kernel `New.modKernel` of (V, S) as a constant times a
  kernel of (S, T), where V has the signs opposite to T.
* `New.Exchange.exists_conj_modKernel_eq_swap`: the complex conjugate of a kernel of (S, T) as a
  kernel of (T, S).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄; its restriction to the norm-one ideles is
  `New.WeilData.upsilonU1`.
* `New.Modulus`: a nonzero ideal 𝔪 of O_E prime to its complex conjugate; `𝔪.ResidueRing` is O_E/𝔪,
  `𝔪.generator` a finite idele generating 𝔪 in Ô, equal to 1 off 𝔪, and `𝔪.primAddChar` the
  primitive additive character x ↦ ψ_f(ȷαᾱ x / 𝔪.generator) of O_E/𝔪.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = χ_{a,b}(g, h) ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)), where
  χ_{a,b}(g, h) = a(det h) b(det g)⁻¹ is `New.pairChar`. The theta kernel `New.pairTheta` S T a b f
  (g, h) is θ(ω_{a,b}(g, h) f), where θ is the theta functional `New.Space.θ`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New

/-!
## The adjoint flip on Weil actions and theta kernels

The change of coordinates `New.flipCoords`, its effect on Weil actions and theta kernels, the
opposite space `New.Seesaw.flipSpace`, and its effect on the polynomial vectors of the Fock model
(`New.flipPoly`, `New.realMap_flipCoords_polyVector`).
-/

/-!
## Flipped and conjugate theta kernels modulo an ideal

A theta kernel `New.modKernel` S T a b 𝔪 D P g h is attached to spaces S, T, characters a, b of
[U(1)], a function D on matrices modulo 𝔪 and a polynomial P. A kernel of one pair is written as a
constant times a kernel of the reversed pair.

The idea: the indicator of a class modulo 𝔪 comes from a translate of the vacuum, and after the flip
this translate is the datum of an additive character modulo 𝔪. Throughout υ is
`New.WeilData.upsilonU1`, and a constant is controlled only through the square of its modulus.
-/

section KernelFlip

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.New.Gf _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Weil _root_.GRHReadable.New.Exchange

variable {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E]
  (𝔪 : Modulus E) (S : Space E n s) (T : Space E m t)

/-- The translate of the vacuum by a vector above 𝔪 is the operator named by the indicator of the
translated integral box, applied to the vacuum. -/
private lemma Modulus.vacTranslate_eq_schrodingerOp_boxIndicator {ι : Type} [Fintype ι]
    [DecidableEq ι] {r : ι → ℤˣ} (X : Space E ι r) (w : ι → Ô E) :
    𝔪.vacTranslate X w =
      X.schrodingerOp 𝔪.places
        (fun x : ι → 𝔸f E ↦
          boxIndicator ι 𝔪.places (x + -(↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ w))
        X.vacElem := by
  have h_idem : idem 𝔪.places.conjClosure * idem 𝔪.places = idem 𝔪.places := by
    grind [idem_mul_self, idem_mul_star, idem_conjClosure_eq_add_star, 𝔪.isConjDisjoint_places]
  rw [vacTranslate, ← isSchwartzBruhat_boxIndicator.schrodingerAct_idem 𝔪.isConjDisjoint_places,
    schrodingerOp_schrodingerAct_boxIndicator 𝔪.isConjDisjoint_places, projOn_vacElem,
    smul_smul _ (idem _), h_idem]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E) in
/-- The module of the idele `𝔪.generator` is the inverse of the number N𝔪 of elements of O_E/𝔪. -/
lemma Modulus.finIdeleAbs_generator :
    finIdeleAbs 𝔪.generator = (card 𝔪.ResidueRing : ℝ)⁻¹ := by
  -- The idele generates the kernel of the reduction of `Ô E` onto `𝔪.ResidueRing`.
  have h_ker : Ideal.span {(⟨𝔪.generator.val, 𝔪.generator_mem⟩ : Ô E)} =
      RingHom.ker 𝔪.reduction := by
    ext x
    rw [RingHom.mem_ker, reduction_eq_zero_iff_generator_inv_mul_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ ↦ by simp [hy], fun hx ↦ ⟨⟨_, hx⟩, Subtype.ext (by simp)⟩⟩
  have h_index : genIndex 𝔪.generator.val = card 𝔪.ResidueRing := by
    rw [genIndex_eq_card isOpen_Ô isCompact_Ô 𝔪.generator_mem (Units.isUnit _), h_ker,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective 𝔪.reduction_surjective).toEquiv,
      Nat.card_eq_fintype_card]
  rw [← h_index, genIndex_eq_inv_finIdeleAbs, inv_inv]

/-- Let u = ḡ / g for the generator g of 𝔪, as a scalar in the finite unitary group of rank m.
For a space V of rank m with signs −t, a space S of rank n and characters a, b there is one
constant C, with |C|² = N𝔪^(mn), such that ω_{a,b}(u, 1) sends the vacuum translate
(`New.Modulus.vacTranslate`) by every integral w to C times the operator named by the lift of the
point mass at the class of w modulo 𝔪, applied to the vacuum. Here ω_{a,b} is `New.pairWeil` of the
pair (V, S), and N𝔪 is the number of elements of O_E/𝔪. -/
private lemma Modulus.exists_pairWeil_vacTranslate (V : Space E m (-t)) (a b : AutChar E) :
    ∃ C : ℂ, ‖C‖ ^ 2 = card 𝔪.ResidueRing ^ (card m * card n) ∧ ∀ w : n × m → Ô E,
      pairWeil V S a b ((1, scalarFin m (divStar (star 𝔪.generator))), 1, 1)
          (𝔪.vacTranslate (V.hom S) w) =
        C • (V.hom S).schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single (𝔪.reduction ∘ w) 1))
          (V.hom S).vacElem := by
  classical
  have h_disj : 𝔪.places.IsConjDisjoint := 𝔪.isConjDisjoint_places
  let u : Gf E m := scalarFin m (divStar (star 𝔪.generator))
  have hu : u ∈ supportedOn m 𝔪.places := by
    simp_all [u, atPlace, scalarFin, generator_spec, map_mul, Units.ext_iff, map_zero, coe_divStar]
  -- `C` is the factor in `pairWeil_schrodingerOp_of_mem_supportedOn`. Above `𝔪` the determinant of
  -- `u` is `g⁻¹ ^ m`, of module `N𝔪 ^ m`.
  let C : ℂ := (a.spaceChar (card m)).val (detOn 𝔪.places (1 : Gf E n).val) /
      (b.spaceChar (card n)).val (detOn 𝔪.places u.val) *
    √(ideleAbs (detOn 𝔪.places u.val)) ^ card n /
    √(ideleAbs (detOn 𝔪.places (1 : Gf E n).val)) ^ card m
  have h_det : detOn 𝔪.places u.val * finIdeleIncl (𝔪.generator ^ card m) = 1 := by
    ext w
    · simp
    · have h_ne : 𝔪.generator.val w ≠ 0 := (𝔪.generator.isUnit.map (evalAt w)).ne_zero
      rw [Units.val_mul, Prod.snd_mul, ← evalAt_apply, map_mul, evalAt_apply, detOn_apply]
      split_ifs with hw
      · simp [u, atPlace, scalarFin, coe_divStar, map_zero, map_mul, h_ne,
          𝔪.generator_apply_of_notMem (𝔪.not_le_star w hw)]
      · simp [𝔪.generator_apply_of_notMem hw]
  have h_abs : ideleAbs (detOn 𝔪.places u.val) = card 𝔪.ResidueRing ^ card m := by
    rw [eq_inv_of_mul_eq_one_left h_det, map_inv]
    change (finIdeleAbs (𝔪.generator ^ card m))⁻¹ = _
    rw [map_pow, finIdeleAbs_generator, inv_pow, inv_inv]
  have h_norm : ‖C‖ ^ 2 = card 𝔪.ResidueRing ^ (card m * card n) := by
    simp [C, h_abs, Circle.norm_coe, ← pow_mul, mul_comm _ 2, pow_mul _ 2]
  simp only [vacTranslate_eq_schrodingerOp_boxIndicator]
  -- `pairWeil_schrodingerOp_of_mem_supportedOn`: `u` acts on a named function by `x ↦ x u`, up to a
  -- constant; the congruence term leaves the equation of the two functions.
  refine ⟨C, h_norm, fun w ↦ (pairWeil_schrodingerOp_of_mem_supportedOn
    h_disj hu (one_mem _) _).trans congr(_ • schrodingerOp _ _ $(?_) _)⟩
  -- Above `𝔪` the scalar `u` is `𝔪.generator⁻¹`, so the box moved by `u` is the coset of `w`:
  -- after unfolding, both sides are indicators, of x u − w / 𝔪.generator and of
  -- (x − w) / 𝔪.generator being integral above 𝔪, and `generator_spec` matches the two conditions.
  rw [𝔪.liftFn_single]
  ext
  simp [u, boxIndicator, mem_integralBox, mem_Ô, vecToMatrix, scalarFin, idem_apply, coe_divStar,
    matrixToVec]
  congr! 6
  grind [generator_spec]

/-- Let c be a unit of Ô such that −c satisfies c̄c = −1 (the form in which the flip takes it), V a
space of rank m with signs −t, and v an integral n × m matrix. The flip φ = `New.flipCoords` for
the unit −c carries the vacuum translate by v (`New.Modulus.vacTranslate`) of Hom(V, S) to the
operator of Hom(S, T) named by the lift of the character ρ ↦ ψ(tr(ρ v)) modulo 𝔪, applied to the
vacuum; here ψ is `New.Modulus.primAddChar` shifted by −c̄. -/
private lemma Modulus.flipCoords_map_vacTranslate {c : (Ô E)ˣ}
    (hc_neg : star ((-c : (Ô E)ˣ) : 𝔸f E) * ((-c : (Ô E)ˣ) : 𝔸f E) = -1) (V : Space E m (-t))
    (v : Matrix n m (Ô E)) :
    (flipCoords (s := s) hc_neg (neg_neg t).symm).map (𝔪.vacTranslate (V.hom S) (matrixToVec v)) =
      (S.hom T).schrodingerOp 𝔪.places
        (𝔪.liftFn ((fun ρ : Matrix m n 𝔪.ResidueRing ↦
          𝔪.primAddChar.mulShift (𝔪.reduction (-star c))
          (ρ * of fun (i : n) (j : m) ↦ 𝔪.reduction (v i j)).trace) ∘ vecToMatrix))
        (S.hom T).vacElem := by
  -- The flipped translate is again a translate of the vacuum, by a vector at the conjugate places,
  -- and the character names it (`schrodingerOp_char_eq_translate_projOn`).
  have hc : star (c : 𝔸f E) * c = -1 := by simpa using hc_neg
  let y : m × n → Ô E := -star (c : Ô E) • matrixToVec v ∘ .swap
  have h_vec : idem 𝔪.places • -(↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ matrixToVec v =
      (flipCoords (s := s) hc_neg (neg_neg t).symm).finEquiv
        (star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ y)) := by
    simp [y, flipCoords, starCoordEquiv, funext_iff, matrixToVec]
    grind
  rw [vacTranslate, h_vec, ← apply_finVec, map_rho, map_vacElem, ← projOn_vacElem (S := 𝔪.places),
    ← 𝔪.schrodingerOp_char_eq_translate_projOn, projOn_vacElem]
  congr with x
  simp [y, vecToMatrix, trace, mul_apply, dotProduct, sum_prod_type, mul_left_comm (x _),
    ← Finset.mul_sum, matrixToVec]

/-- Flip of a pair. Let c be a unit of Ô with c̄c = −1, T a space of rank m, V a space with the
opposite signs whose point is (1, c) times that of T (hypothesis `hV`), and S a space of rank n.
Thus T has the negated form of V and the point of V times (1, c⁻¹), where c⁻¹ = −c̄. For characters
a, b of [U(1)] there is a complex C such that (a) |C|² · N𝔪^(mn) = 1, N𝔪^(mn) being the number of
m × n matrices over O_E/𝔪, and (b) θ^{V,S}_{a,b}[D,P](g⁻,h) = C θ^{S,T}_{b⁻¹υⁿ,a⁻¹υᵐ}[D̂,P′](h,gu)
for all D, P, g, h. Here θ[D,P] is the kernel `New.modKernel` of the function D modulo 𝔪 and the
polynomial P, and g⁻ = `New.G.neg` g is g in the group of V. The character υ is the splitting
character restricted to the norm-one ideles. D̂(ρ) = ∑_v D(v)ψ(−c̄ tr ρv), where
ψ = `New.Modulus.primAddChar` is the primitive character of O_E/𝔪. P′ = `New.flipPoly` of P sends
X_(τ,i,j) to −s_i t_j X_(τ,j,i). u = `New.Modulus.flipScalar` of rank m is the scalar ū₀/u₀, with u₀
equal to α times the idele generating 𝔪, placed at the finite places. -/
lemma Modulus.exists_modKernel_flip (c : (Ô E)ˣ) (hc : star (c : 𝔸f E) * c = -1)
    (V : Space E m (-t)) (hV : ((1, c) : 𝔸 E) • (T.x : Matrix m m (𝔸 E)) = V.x) (a b : AutChar E) :
    ∃ C : ℂ,
      ‖C‖ ^ 2 * card 𝔪.ResidueRing ^ (card m * card n) = 1 ∧
      ∀ (D : Matrix n m 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n × m) ℂ)
        (g : G E t) (h : G E s),
        modKernel V S a b 𝔪 D P (G.neg g) h =
          C * modKernel S T (b⁻¹ * upsilonU1 ^ card n) (a⁻¹ * upsilonU1 ^ card m) 𝔪
            (matrixFourier (𝔪.primAddChar.mulShift (𝔪.reduction (-star c))) D) (flipPoly t s P) h
            (g * (1, 𝔪.flipScalar m)) := by
  classical
  -- By linearity take for `D` the indicator of one class `v`. The scalar `u` carries a translate
  -- of the vacuum to `C` times the datum of `D`; `exists_pairTheta_flip` flips the kernel of that
  -- translate, and the flipped translate is the datum of the character `ρ ↦ ψ (tr (ρ v))`.
  let u : Gf E m := scalarFin m (divStar (star 𝔪.generator))
  obtain ⟨C, hC_norm, hC⟩ := 𝔪.exists_pairWeil_vacTranslate S V a b
  -- The scalar `l = ᾱ / α` links the points of `T` and `V` as the flip requires.
  let l : G E t := (1, scalarFin m (divStar (star α)))
  have h_point : (T.x : Matrix m m (𝔸 E)) * l.adeleMatrix = star (flipIdele (-c) 1 : 𝔸 E) •
    V.x := by
    simp [l, ← hV, val_flipIdele, smul_smul, Prod.star_def, adeleMatrix_scalarFin, coe_divStar]
    grind
  have hc_neg : star ((-c : (Ô E)ˣ) : 𝔸f E) * ((-c : (Ô E)ˣ) : 𝔸f E) = -1 := by simpa using hc
  -- `exists_pairTheta_flip`: a number `z` of modulus one relates the theta function of `(V, S)` at
  -- `(g, h)` to that of `(S, T)` at `(h, l g)`, for the datum moved by `flipCoords`.
  obtain ⟨z, hz, h_flip⟩ := exists_pairTheta_flip hc_neg (neg_neg t).symm V S T l h_point b
  have h_norm : ‖(z * C)⁻¹‖ ^ 2 * card 𝔪.ResidueRing ^ (card m * card n) = 1 := by
    rw [norm_inv, norm_mul, hz, one_mul, inv_pow, hC_norm, inv_mul_cancel₀ (by positivity)]
  refine ⟨(z * C)⁻¹, h_norm, fun D P g h ↦ ?_⟩
  let ψ : AddChar 𝔪.ResidueRing ℂ := 𝔪.primAddChar.mulShift (𝔪.reduction (-star c))
  have h_single (v : Matrix n m 𝔪.ResidueRing) :
      z * C * modKernel V S a b 𝔪 (Pi.single v 1) P (.neg g) h =
        modKernel S T (b⁻¹ * upsilonU1 ^ card n) (a⁻¹ * upsilonU1 ^ card m) 𝔪
          (fun ρ ↦ ψ (ρ * v).trace) (flipPoly t s P) h (g * (1, 𝔪.flipScalar m)) := by
    obtain ⟨v, rfl⟩ := 𝔪.reduction_surjective.comp_left.comp_left v
    have h_mat : (g * (1, 𝔪.flipScalar m)).adeleMatrix = l.adeleMatrix *
      (G.neg g * (1, u)).adeleMatrix := by
      -- `-map_mul` keeps the image of a product whole, in the form that `grind` matches.
      simp [l, u, flipScalar, -map_mul, smul_smul, adeleMatrix_scalarFin, coe_divStar]
      grind
    -- Move `(1, u)` from the datum into the group argument (`hC`, `pairTheta_mul`), then flip.
    calc
      _ = z * pairTheta V S a b
            (integrated _ (Fock.polyVector _ P) (𝔪.vacTranslate (V.hom S) (matrixToVec v)))
            (G.neg g * (1, u), h) := by
        -- `erw`, `rfl`: `modKernel` and `modDatum` unfold, and `pairTheta` is linear in the datum,
        -- only up to definitional unfolding.
        erw [modKernel, modDatum, Pi.single_comp_equiv (.curry ..), mul_assoc, ← smul_eq_mul C,
          ← map_smul, ← map_smul, ← map_smul, ← hC, ← pairWeil_integrated_fin, ← pairTheta,
          ← pairTheta_mul, Prod.mk_mul_mk, mul_one h]
        rfl
      _ = _ := by
        -- `erw`, `rfl`: the flipped datum matches `pairTheta` and `modKernel` only after unfolding.
        erw [← h_flip _ _ _ _ _ h_mat, map_integrated, realMap_flipCoords_polyVector,
          𝔪.flipCoords_map_vacTranslate S T hc_neg V v]
        rfl
  -- Expand `D` in indicators of classes; both kernels are linear in their datum.
  have h_ft : matrixFourier ψ D = ∑ v, D v • fun ρ ↦ ψ (ρ * v).trace := (Finset.sum_fn ..).symm
  have hzC_ne : z * C ≠ 0 := fun h0 ↦ by simp [h0] at h_norm
  nth_rw 1 [eq_inv_mul_iff_mul_eq₀ hzC_ne, pi_eq_sum_univ' D, h_ft, ← modKernelBilin_apply,
    ← modKernelBilin_apply]
  simp [Finset.mul_sum, mul_left_comm _ (D _), h_single]

/-- Flip for lines. Let S have rank n, let ε = ±1 in ℤˣ, and let L, L′ be the standard lines
`New.signedSpace` of signs −ε and ε. For every modulus 𝔪, characters b, a′ and k in the finite
unitary group of rank one there are an additive character ψ of O_E/𝔪 and a nonzero c such that
(a) |c|² · N𝔪ⁿ = 1, N𝔪ⁿ being the number of columns of length n over O_E/𝔪, and
(b) θ^{L,S}_{1,b}[D,P](k,h) = c θ^{S,L′}_{a′,υ}[D̂,P′](h,kf) for all P, D, h.
Here θ[D,P] is `New.modKernel`, υ is `New.WeilData.upsilonU1`, D̂ is the Fourier transform
`New.Exchange.matrixFourier` of D for ψ, P′ is the signed transpose `New.flipPoly` of P,
f = `New.Modulus.flipScalar`, and k, kf are placed at the finite places. Any a′ is allowed since c
may depend on k. -/
lemma exists_modKernel_flip_line (ε : ℤˣ) (𝔪 : Modulus E) (b a' : AutChar E) (k : Gf E Unit) :
    ∃ ψ : AddChar 𝔪.ResidueRing ℂ, ∃ c : ℂˣ,
      ‖(c : ℂ)‖ ^ 2 * card (n → 𝔪.ResidueRing) = 1 ∧
      ∀ (P : MvPolynomial (InfinitePlace E × n × Unit) ℂ) (D : Matrix n Unit 𝔪.ResidueRing → ℂ)
        (h : G E s),
        modKernel (signedSpace E fun _ : Unit ↦ -ε) S 1 b 𝔪 D P (1, k) h =
          c * modKernel S (signedSpace E fun _ : Unit ↦ ε) a' upsilonU1 𝔪 (matrixFourier ψ D)
            (flipPoly (fun _ : Unit ↦ ε) s P) h (1, k * 𝔪.flipScalar Unit) := by
  -- The line of sign `-ε` is the flip of the line of sign `ε` for the unit `c₀ = normNegOne ^ ε`;
  -- passing to an arbitrary character `a'` costs a phase by `modKernel_twist`.
  let c₀ : (Ô E)ˣ := normNegOne ^ (ε : ℤ)
  have h_star_c₀ : star (c₀ : 𝔸f E) * c₀ = -1 := by
    fin_cases ε <;> simp [c₀, normNegOne_inv, mul_comm ((normNegOne : (Ô E)ˣ) : 𝔸f E)]
  have h_point :
      ((1, c₀) : 𝔸 E) • ((signedSpace E fun _ : Unit ↦ ε).x : Matrix Unit Unit (𝔸 E)) =
        (signedSpace E fun _ : Unit ↦ -ε).x := by
    fin_cases ε <;> simp [c₀, signedSpace, ← ext_iff, normNegOneIdele, normNegOne_inv]
  -- The flip of a pair, for T the line of sign `ε` and V the line of sign `-ε`.
  obtain ⟨C, hC, h_flip⟩ := 𝔪.exists_modKernel_flip S _ c₀ h_star_c₀ _ h_point 1 b
  have hC_ne : C ≠ 0 := fun hC_zero ↦ by simp [hC_zero] at hC
  let μ : AutChar E := b⁻¹ * upsilonU1 ^ card n / a'
  let g : G E fun _ : Unit ↦ ε := (1, k * 𝔪.flipScalar Unit)
  let c : ℂˣ := Units.mk0 C hC_ne * Circle.toUnits (μ.val g.det)
  refine ⟨𝔪.primAddChar.mulShift (𝔪.reduction (-star c₀)), c,
    by simpa [c, Circle.norm_coe] using hC, fun P D h ↦ (h_flip D P (1, k) h).trans ?_⟩
  rw [← mul_div_cancel a' (_ * _), inv_one, mul_comm 1, modKernel_twist]
  simp [c, μ, g, field]

end KernelFlip

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelDecay
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

section ModularDataDecay

open _root_.GRHReadable.New.Rows _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.IsLocalRing

variable {E n n' : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

variable [WeilData E]

/-- The datum is linear in `Ψ`: it is the combination of the data of the indicator functions of
single matrices. -/
lemma modDatum_eq_sum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
    modDatum S T 𝔪 Ψ v = ∑ x : Matrix n' n 𝔪.ResidueRing,
      Ψ x • modDatum S T 𝔪 (Pi.single x 1) v := by
  have h_sum : Ψ ∘ vecToMatrix = ∑ x, Ψ x • Pi.single x 1 ∘ vecToMatrix := by
    simp [funext_iff, Pi.single_apply]
  simp [modDatum, h_sum]

end ModularDataDecay

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.DiagonalTurns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Turns on the diagonal, and the transfer of periods from the first path to the last

A turn on the diagonal replaces the node `(j, j)` of a path through the two grids by
`(j + 1, j + 1)`. A seesaw moves the period to the space `S = Ỹ^(j+1)_j = Y^(j+1)_j` common to both
paths, where the line contributes a theta kernel. There the line is reversed and the two maps are
exchanged, and a second seesaw moves the period on. Together with the turns off the diagonal this
transfers the periods from the first path to the last.

## Main definitions and results

* `New.Data.columnPeriod`, `New.Data.rowPeriod`: the integrals over the group of `S`.
* `New.Data.isProportional_of_columnPeriod`, `New.Data.IsProportional.exists_rowPeriod_eq_mul`: the
  seesaws.
* `New.Data.exists_columnLineKernel_eq`: reversing the line.
* `New.Data.exists_transfersPeriods_of_turn`: one turn, with the absolute value of its constant.
* `New.Data.exists_transfersPeriods_first_last`: the `m ^ 2` turns composed.

Notions from other files:
* `D.gridSpace 0 false a b` is the space `Y^a_b` and `D.gridSpace 0 true a b` is `Ỹ^b_a`; their
  bases are indexed by `D.GridIndex`.
* `modKernel S T a b 𝔪 Ψ p` is the theta kernel of the pair `(S, T)` with characters `a`, `b` of
  `[U(1)]`, for a function `Ψ` on matrices modulo `𝔪` and a polynomial `p`. On a space of rank `k`
  the character `a` gives the splitting character `New.AutChar.spaceChar`, the base change of `a`
  times `υ ^ (-k)`.
* `D.GridForm false a b` holds the conjugate forms on `Y^a_b`, and `D.GridForm true a b` the forms
  on `Ỹ^b_a`. In sums over tuples of matrices, one for each edge, the letter `S` names the tuple.
* `IsProportional Γ Ψ Ξ`, written `Ψ ∝ Ξ`: the periods of `Ψ` on the path `Γ` are multiples of `Ξ`
  by numbers that depend neither on the twist nor on the forms.
* `TransfersPeriods Γ' Γ k c`: path data `Ψ'` on `Γ'` give path data `Ψ` on `Γ`, with the bound for
  the number of roots of unity in a value multiplied by `k`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`.
* `D.HasAbsUpToNormPower c f`: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²`, with `Q` the modulus of the twist `ϑ`
  and with `C`, `k` independent of `ϑ`.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule

variable {P : Parameters} {D : Data P} {j : ℕ}

/-- The weight function of `columnLineKernel` at a point `g` of the group of `Ỹ^(j+1)_j` is the
theta kernel from the line `E ẽ_j` to `S = Y^(j+1)_j`, for the point mass at the column `v` and the
polynomial `p`, taken at `flipScalar ^ j` on the line and at the image `subdiagMap g` of `g` in the
group of `S`. -/
lemma columnLineKernel_weightFn (j : ℕ) (ϑ : D.MFoldTwist)
    (v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing)
    (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
    (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    (columnLineKernel j ϑ v p).weightFn g =
      modKernel (signedSpace D.E fun _ : Unit ↦ (-1) ^ j) (D.gridSpace 0 false (j + 1) j) 1
        (gridChar ϑ false j (D.GridIndex false (j + 1) j)) (gridModulus ϑ) (Pi.single v 1) p
        (1, (gridModulus ϑ).flipScalar ^ j) (D.subdiagMap j g) :=
  rfl

/-- The weight function of `rowLineKernel` at a point `g` of the group of `Ỹ^(j+1)_j` is the theta
kernel from `S = Y^(j+1)_j` to the line `E ẽ_(j+1)`, for the point mass at the row `v'` and the
polynomial `p`, taken at the image `subdiagMap g` of `g` in the group of `S` and at
`flipScalar ^ (j + 1)` on the line. -/
lemma rowLineKernel_weightFn (j : ℕ) (ϑ : D.MFoldTwist)
    (v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing)
    (p : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
    (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    (rowLineKernel j ϑ v' p).weightFn g =
      modKernel (D.gridSpace 0 false (j + 1) j) (signedSpace D.E fun _ : Unit ↦ (-1) ^ (j + 1))
        (gridChar ϑ true j (D.GridIndex false (j + 1) j)) WeilData.upsilonU1 (gridModulus ϑ)
        (Pi.single v' 1) p (D.subdiagMap j g) (1, (gridModulus ϑ).flipScalar ^ (j + 1)) :=
  rfl

/-- The theta kernel is linear in the function `Ψ` on matrices modulo `𝔪`: it is the sum of the
kernels of the point masses, weighted by `Ψ`. -/
lemma modKernel_eq_sum_single {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space D.E n s) (T : Space D.E n' s')
    (a b : AutChar D.E) (𝔪 : Modulus D.E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (p : MvPolynomial (D.Φ × n' × n) ℂ) (g : New.G D.E s) (h : New.G D.E s') :
    modKernel S T a b 𝔪 Ψ p g h =
      ∑ v : Matrix n' n 𝔪.ResidueRing, Ψ v * modKernel S T a b 𝔪 (Pi.single v 1) p g h := by
  simp [modKernel, pairTheta, modDatum_eq_sum _ _ Ψ]

/-- Reversing the line: the kernel from the line `E ẽ_j = Ỹ^j_j ⊖ Y^j_j` with column `v` is, up to a
factor `c` with `‖c‖² = (Nm 𝔪) ^ (-rk S)`, the Fourier transform of the kernels to the line
`E ẽ_(j+1)` with rows `v'`, with respect to an additive character `ψ`. Here `𝔪 = gridModulus ϑ` and
`S = Y^(j+1)_j`. The map `τ` of polynomials does not depend on the twist. -/
lemma exists_columnLineKernel_eq_oai (D : Data P) (j : ℕ) :
    ∃ (τ : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ →
        MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
      (ψ : ∀ ϑ : D.MFoldTwist, AddChar (gridModulus ϑ).ResidueRing ℂ) (c : D.MFoldTwist → ℂˣ),
      (∀ ϑ : D.MFoldTwist,
        ‖(c ϑ : ℂ)‖ ^ 2 * card (D.GridIndex false (j + 1) j → (gridModulus ϑ).ResidueRing) = 1) ∧
      ∀ (ϑ : D.MFoldTwist)
        (v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing)
        (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
        (g : New.G D.E (D.gridSigns true 0 j (j + 1))),
        (columnLineKernel j ϑ v p).weightFn g =
          c ϑ * ∑ v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing,
            ψ ϑ (v' * v).trace * (rowLineKernel j ϑ v' (τ p)).weightFn g := by
  let τ := flipPoly (E := D.E) (fun _ : Unit ↦ (-1) ^ (j + 1)) (D.gridSigns false 0 (j + 1) j)
  have h_flip (ϑ : D.MFoldTwist) : ∃ (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) (c : ℂˣ),
      ‖(c : ℂ)‖ ^ 2 * card (D.GridIndex false (j + 1) j → (gridModulus ϑ).ResidueRing) = 1 ∧
      ∀ (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
        (f : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing → ℂ)
        (h : New.G D.E (D.gridSigns false 0 (j + 1) j)),
        modKernel (signedSpace D.E fun _ : Unit ↦ (-1) ^ j) (D.gridSpace 0 false (j + 1) j) 1
            (gridChar ϑ false j (D.GridIndex false (j + 1) j)) (gridModulus ϑ) f p
            (1, (gridModulus ϑ).flipScalar ^ j) h =
          c * modKernel (D.gridSpace 0 false (j + 1) j)
            (signedSpace D.E fun _ : Unit ↦ (-1) ^ (j + 1))
            (gridChar ϑ true j (D.GridIndex false (j + 1) j)) WeilData.upsilonU1 (gridModulus ϑ)
            (matrixFourier ψ f) (τ p) h (1, (gridModulus ϑ).flipScalar ^ (j + 1)) := by
    rw [show (-1 : ℤˣ) ^ j = -(-1) ^ (j + 1) by simp [pow_succ],
      pow_succ ((gridModulus ϑ).flipScalar Unit)]
    apply exists_modKernel_flip_line
  choose ψ c h_norm h_kernel using h_flip
  refine ⟨τ, ψ, c, h_norm, fun ϑ v p g ↦ ?_⟩
  rw [columnLineKernel_weightFn, h_kernel, modKernel_eq_sum_single]
  -- The Fourier transform of the point mass at `v` takes the value `ψ (v' * v).trace` at `v'`.
  simp [rowLineKernel_weightFn, matrixFourier, Pi.single_apply]

end New.Data

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Data.exists_columnLineKernel_eq_oai := @GRHReadable.New.Data.exists_columnLineKernel_eq_oai
