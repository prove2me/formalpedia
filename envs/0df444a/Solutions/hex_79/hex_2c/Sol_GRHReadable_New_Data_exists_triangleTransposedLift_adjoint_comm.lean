-- Prove2me | solution 1 for GRHReadable.New.Data.exists_triangleTransposedLift_adjoint_comm
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:15:08.874842+00:00
-- url     : https://prove2.me/submissions/5862e21d-ed2b-4dae-9f5d-88f387bd2bcf

import Mathlib
import Definitions.hex_68.hex_58.Def_GRHReadableT184
import Theorems.hex_dc.hex_94.Thm_GRHReadable_New_Data_exists_squareLaw_triangleReversedLift

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Basic
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Automorphic forms on adelic unitary groups, the Petersson product and rapid decay

This file studies functions on the adelic unitary group G = G_∞ × G_f of a hermitian space V over E
with signs s. Here Γ = `V.Γ` is its group of rational points, and `V.quotMeasure` is the measure for
integrals over Γ\G. The forms of type e (see `New.Space.IsForm` below) make up an inner product
space under the Petersson product and carry an action of G_f. The height `New.Space.height` is the
inverse of the first minimum `New.Space.firstMinimum`, cut off at `1`. Moderate growth and rapid
decay are measured against the height, and the rapidly decaying automorphic functions form a
subrepresentation. When Γ is cocompact, in particular when all signs of V are equal, every
automorphic function has rapid decay.

## Main definitions and results

* `New.Space.IsAutomorphic`: continuous, left Γ-invariant functions with a level.
* `New.Space.IsForm`: bounded automorphic functions that are fixed by convolution with a kernel e if
  e is integrable (for e not integrable this condition is empty). A form is bounded and measurable
  (`IsBoundedMeasurable`, which follows from bounded and continuous), hence lies in L²(Γ\G).
* `New.Space.Form`: the space of these forms, an inner product space under the Petersson product
  `New.Space.petersson`, with the action `New.Space.formRep` of G_f.
* `New.Space.rapidFunctions`: the automorphic functions of rapid decay form a subrepresentation.
* `New.Space.isRapid_of_isCocompact`: continuous Γ-invariant functions are rapid when Γ is
  cocompact.
* `New.Space.IsAutomorphic.mem_rapidFunctions`: automorphic functions are rapid when all signs are
  equal.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.Γ`: for a space (J, x), the subgroup x^{-1} U(J)(E) x of G, the image of the rational
  unitary group.
* `New.GInf`: the archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.Space.IsModerate`, `New.Space.IsRapid`: |F| ≤ C·ht^B for some C and B; |F|·ht^B is bounded
  for every B.

## Relation to the literature

Known result: automorphic forms on unitary groups and their rapid decay. Cusp forms are treated in
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

noncomputable section

/-!
## Automorphic functions, automorphic forms and the Petersson product

* `New.typeKernel`, `New.realConv`: the product kernel on G_∞ of given parameters, and right
  convolution over G_∞.
* `New.ThetaKernel`: the data of a kernel on the product of two groups that is invariant under the
  rational points; it is used for theta lifts of forms.
-/

section Defs

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Submodule

namespace New

end New

end Defs

/-!
## Heights and rapidly decaying functions

* `New.Space.exists_height_le_mul`: the height changes by a bounded factor under rational points on
  the left and a compact set on the right.
-/

section Growth

open _root_.Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F M : G E s → ℂ} {B : ℕ} {K : Set (G E s)}

/-! ### The height -/

/-! ### Rapidly decaying functions -/

/-- The complex conjugate of a rapidly decaying automorphic function is one as well. -/
theorem star_mem_rapidFunctions (hF : F ∈ V.rapidFunctions) : star F ∈ V.rapidFunctions := by
  obtain ⟨hF_aut, hF_rapid⟩ := hF
  exact ⟨hF_aut.conj, fun B ↦ by simpa only [Pi.star_apply, norm_star] using hF_rapid B⟩

end New.Space

end Growth

/-! ## Rapid decay on definite spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convolution over real points, cusp kernels, the Petersson product and Poincaré series

Let G = G_∞ × G_f be the adelic unitary group, and let R(α)F(g) = ∫ α(x) F(gx) dx over G_∞ be right
convolution over the real points (`New.realConv`). For integrable α, R(α) preserves bounded
automorphic functions, and convolving with an idempotent kernel e produces forms of type e. The
product of discrete series kernels over the infinite places is a cusp kernel under a gap condition.
For the Petersson product, right translation is unitary, and a cusp kernel e projects every real
translate of a form of type e to a multiple of it. A bounded Poincaré series, projected term by
term, is a form.

## Main definitions and results

* `New.continuous_realConv`, `New.Space.isAutomorphic_realConv`: for integrable α, R(α)F is
  continuous when F is bounded, measurable and has an open level, and it is automorphic and bounded
  when F is also invariant under the rational points.
* `New.Space.exists_form_eq_realConv`: convolving with an idempotent kernel gives a form of type e.
* `New.IsCuspKernel`: minimal idempotents e on G_∞ with a moment of order B + 1 and decay of order
  B, and with α ∗ e = e for some continuous compactly supported α.
* `New.isCuspKernel_typeKernel`: the product kernel `New.typeKernel` over the infinite places is
  such a kernel when the parameters satisfy a gap condition.
* `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate`: `e` projects
  each real translate of a form to a multiple of the form.
* `New.Space.exists_form_eq_tsum_of_fixesLeft`: if an absolutely bounded sum of measurable functions
  is left invariant under `V.Γ` and has level `K`, projecting each term by R(e) gives a form of type
  `e`; `New.Space.exists_form_eq_tsum` is the case of a sum over `V.Γ` of translates of one
  function. `New.levelSpace (V.formRep e) K` is the space of forms of type `e` fixed by the open
  subgroup `K` of the finite points.

Notions from other files:
* `New.Space.IsAutomorphic`: continuous, left invariant under the rational points `V.Γ`, and right
  invariant under some open subgroup of G_f.
* `New.HCParam.dsKernel`: for a parameter l = 2λ, the function e_λ on U(diag s), the formal degree
  times the conjugate of the discrete series coefficient c_λ (`New.HCParam.dsCoeff`).
* `New.IsIdempotentKernel` (part of `New.IsCuspKernel`): e is continuous and integrable, e(g⁻¹) is
  the conjugate of e(g), e(1) ≠ 0, and ∫ e(z)e(x⁻¹z⁻¹y) dz = e(x⁻¹)e(y)/e(1).
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.quotMeasure`: the measure on `G` that computes integrals over `Γ \ G`.

## Relation to the literature

Known result: convolution over real points, cusp kernels, the Petersson product and Poincaré series
projected to forms, from the theory of cusp forms. For sources see
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

/-! ## Convolution over the real points; cusp kernels -/

section RealConvolution

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.CompactlySupported _root_.Asymptotics

namespace New

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ} {α : GInf E s → ℂ}

/-- The complex conjugate of a cusp kernel of order `B` is a cusp kernel of order `B`. -/
theorem IsCuspKernel.star {B : ℕ} {e : GInf E s → ℂ} (he : IsCuspKernel B e) :
    IsCuspKernel B (star e) where
  continuous := he.continuous.star
  integrable := (starL' ℝ).integrable_comp_iff.2 he.integrable
  apply_inv g := by simp [he.apply_inv]
  apply_one_ne_zero := by simpa using he.apply_one_ne_zero
  convolution_eq x y := by
    simpa [← integral_conj] using congrArg (starRingEnd ℂ) (he.convolution_eq x y)
  integrable_moment := by simpa using he.integrable_moment
  exists_bump := he.exists_bump.elim fun α hα ↦
    -- Conjugate the equation `α ∗ e = e`.
    ⟨Star.star α, fun y ↦ by simpa [← integral_conj] using congrArg (starRingEnd ℂ) (hα y)⟩
  decay := by simpa using he.decay

end New

end RealConvolution

/-!
## The Petersson product under translation and convolution

The product `New.Space.petersson F F'` is the integral of `conj F * F'` over `Γ \ G`. A form of type
`e` (`New.Space.IsForm`) is a bounded automorphic function fixed by `realConv e` when `e` is
integrable.

In `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate` and
`New.Space.IsForm.petersson_realConv_realConv`, `e` is taken to be a cusp kernel
(`New.IsCuspKernel`), though of its properties only those of an idempotent kernel are used.
-/

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Avatar.HeckeBaseChange
attribute [-instance] _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Base change of U(1) and Hecke characters, their L-functions and parallel twists

Let `E` be a CM field with CM type `Φ`. A character `ν` of `U(1)(𝔸)` trivial on rational points
gives by base change the Hecke character `x ↦ ν(x / x̄)` of `E`. For `e ≠ 0` and `S` finite, its
`L`-function without the factors at `S ∪ S̄` does not vanish at real `s ≥ 1`. Algebraic Hecke
characters are also base changed along the norm.

## Main definitions and results

* `New.AutChar.L`: the Euler product of the base change, without the factors at `S ∪ S̄`.
* `New.AutChar.HasWeight.L_ne_zero`: for `e ≠ 0` and `S` finite, this `L`-function does not vanish
  at real `s ≥ 1`.
* `New.AutChar.HasWeight.toAlgebraic`: the algebraic Hecke character
  `ν(x / x̄) υ(x)^{-k} |x|^{j - k/2}`, with `υ` the splitting character of `New.SplittingChar`.
* `New.Variety.exists_twist_algHeckeChar`: twisting ρ by ω, controlled at the places w where ω is
  unramified and its type is one natural number d. The twist is by χ^d·μ, with χ the cyclotomic
  character and μ the ℓ-adic avatar of ω|·|^(−d), whose type vanishes over w.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.HeckeChar`: The group of unitary Hecke characters of E: continuous circle-valued characters
  of the idele group trivial on principal ideles.
* `New.IsHeckeOfType`: The character ψ of the finite ideles is the finite part of a Hecke character
  of type n: its kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×.
* `New.IsHeckeOfType.toAlgebraic`: the algebraic character `ψ |·|^{k/2}` of infinity type `m`, for
  `ψ` of type `m (Φ w) - m (Φ̄ w)` with `m (Φ w) + m (Φ̄ w) = k` at every infinite place `w`.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.heckeCoeff` φ S: the value of φ at the chosen uniformiser at v for v outside S, and 0 for v
  in S; `New.eulerProd` a is the Euler product ∏_v (1 - a_v q_v^(-s))⁻¹.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne`,
`Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Global.CMSplittingCharacters`
for sources.
-/

noncomputable section

namespace New

/-!
## Base change of U(1) characters: L-function and algebraicity

Conventions: `ν.HasWeight e ψ` says that `ν` has weight `e` at infinity and tame part `ψ` (one
character `ψ w` of each residue field). `star` is complex conjugation, also on places. `χ.finPart`
is the restriction to finite ideles, and `χ.atUniformizer w` is the value at the chosen uniformiser
at `w`.
-/

section AutCharLFunction

open _root_.GRHReadable.New.WeilData _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.Real _root_.GRHReadable.New.Variety

variable {E : Type _} [Field E] [CMType E] {e : NumberField.InfinitePlace E → ℤ} (ν : AutChar E)

namespace AutChar.HasWeight

variable {ν} {S : Set (FinPlace E)}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} [h : ν.HasWeight e ψ]
  {w : FinPlace E} (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1)

include h

/-- Let `ν` have weight `e` and tame part `ψ`, with `ψ w` and `ψ w̄` trivial. Then the Hecke
character `x ↦ ν (x / x̄)` takes mutually inverse values at the chosen uniformisers at `w̄` and at
`w`. -/
lemma atUniformizer_star (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1) :
    ν.baseChange.atUniformizer (star w) = (ν.baseChange.atUniformizer w)⁻¹ := by
  have h_unr : CharUnramifiedAt ν.baseChange.finPart (star w) :=
    h.charUnramifiedAt hψ_star (by rwa [star_star])
  -- Conjugation inverts `x / x̄`, so it inverts the value of the base change.
  have h_div (x : (𝔸f E)ˣ) :
      divStar (.map (.inr (NumberField.InfinitePlace E → ℂ) (𝔸f E)) (star x) : (𝔸 E)ˣ) =
        (divStar (.map (.inr (NumberField.InfinitePlace E → ℂ) (𝔸f E)) x))⁻¹ :=
    Subtype.ext (Prod.ext (star_mul_star _ _) (star_mul' _ _)).symm
  have h_star (x : (𝔸f E)ˣ) : ν.baseChange.finPart (star x) = (ν.baseChange.finPart x)⁻¹ := by
    simp [HeckeChar.finPart, baseChange_apply_coe_toFun, h_div, Units.ext_iff]
  -- The conjugate of the uniformiser at `w` is a uniformiser at `star w`, where `ν.baseChange` is
  -- unramified.
  simpa [star_locIdele, h_unr.apply_locIdele_eq_zpow (.map _ _), HeckeChar.atUniformizer,
    Units.ext_iff]
    using h_star (locIdele w (uniformizer w))

/-- Let ν be a continuous circle-valued character of the norm-one adeles of the CM field E that is
trivial on E. Suppose ν has weight `e` and tame part `ψ`: almost all residue characters ψ_w are
trivial, and ν(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part. If
ψ_v = 1 for all v ∉ S, then `ν⁻¹` and `ν` have the same `L`-function without the factors at
`S ∪ S̄`. -/
theorem L_inv (hS : ∀ v : FinPlace E, v ∉ S → ψ v = 1) : ν⁻¹.L S = ν.L S := by
  -- The Euler factor of `ν⁻¹` at `v` is that of `ν` at `star v`: both coefficients are `0` on
  -- `S ∪ S̄`, and outside it conjugation of the prime inverts the value of the base change.
  let c : FinPlace E → ℂ := heckeCoeff ν.baseChange.finPart S.conjClosure
  have h_coeff (v : FinPlace E) :
      heckeCoeff ν⁻¹.baseChange.finPart S.conjClosure v = c (star v) := by
    have hv_star : star v ∈ S.conjClosure ↔ v ∈ S.conjClosure := by simp [Set.conjClosure, or_comm]
    unfold c heckeCoeff
    by_cases hv : v ∈ S.conjClosure
    · rw [Set.indicator_of_notMem (not_not.mpr hv),
        Set.indicator_of_notMem (not_not.mpr (hv_star.mpr hv))]
    · obtain ⟨hv_out, hv_star_out⟩ : v ∉ S ∧ star v ∉ S := by
        simpa [Set.conjClosure, not_or] using hv
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem (mt hv_star.mp hv)]
      simpa [HeckeChar.atUniformizer] using
        (h.atUniformizer_star (hS v hv_out) (hS (star v) hv_star_out)).symm
  -- Reindex the sum over the primes by conjugation, which preserves the norm `q`.
  have h_sum (s : ℝ) :
      ∑' v : FinPlace E, Complex.log (1 + -(c (star v) * (v.q : ℂ) ^ (-s : ℂ))) =
        ∑' v : FinPlace E, Complex.log (1 + -(c v * (v.q : ℂ) ^ (-s : ℂ))) := by
    simpa [q_star] using (Function.Involutive.toPerm star star_involutive).tsum_eq
      fun v : FinPlace E ↦ Complex.log (1 + -(c v * (v.q : ℂ) ^ (-s : ℂ)))
  unfold AutChar.L eulerProd
  simp only [h_coeff, h_sum]
  rfl

end AutChar.HasWeight

end AutCharLFunction

/-!
## Base change of algebraic Hecke characters and twists of parallel type

An element ω of `New.AlgHeckeChar` E is a pair (θ, n). Here θ = ω.1.1 is a character of the finite
ideles with open kernel, n = ω.1.2.toAdd is its type, and θ(x) = ∏_σ σ(x)^(−n_σ) on E^×.
`New.GaloisRep.IsSphericalAbove` ρ R J w P says that above w, ρ is unramified or crystalline, its
jump multiplicities are related to J by R, and P kills every geometric Frobenius.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.BlockRule
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.kTypeNormSq_pos _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The block rule for corresponding parameters

The block rule compares two discrete series parameters at one place through their shifted entries.
This file proves that it is equivalent to matching for the oscillator pair, that it is kept by a
swap, a negation and a shift, and gives its form for a pair with one character. In the code all
entries are doubled, so that they are integers.

Notions from other files:
* `HCParam s`: an integer vector l = 2λ indexed by the domain of the signs s; `toHCParam s l` is l
  read as such a vector.
* `HasGap h`: the entries of l are distinct, of the parity of n − 1 for n entries, and those of
  opposite signs differ by at least 2h.
* `FockDualPair.std t s γ δ`: the oscillator pair with rows for the signs t, columns for the signs
  s, row shift γ and column shift δ + n' for n' rows (the constants added on the diagonal).
* `IsMatch`: both parameters have gap 500(n+n')³ and each row and each column is either matched,
  with a sign condition, or lies in the central range left by the difference of the ranks.
* `centredParam`: the entry of a row less twice the row shift, plus the number of columns; `swap`
  exchanges rows and columns.
* `IsMatchedPair`: the centred entries of a row and a column are opposite, and their signs times the
  centred row entry exceed the absolute difference of the ranks.

## Relation to the literature

Known result: the shape of the theta correspondence of discrete series parameters. Only statements
about the parameters, as integer vectors, are proved here. Sources: J.-S. Li, Theta lifting for
unitary representations with nonzero cohomology, Duke Math. J. 61 (1990); A. Paul, First occurrence
for the dual pairs (U(p,q), U(r,s)), Canad. J. Math. 51 (1999), 636–657.
-/

noncomputable section

namespace New

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset

section BlockRule
variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {γ γ' : ℤ} {l : HCParam s} {l' : HCParam t}

/-- The block rule `IsBlockRule γ γ' l l'` is stated for spaces S, T of ranks n, n' with signs s, t,
doubled parameters l = 2λ, l' = 2λ', and γ = wt χ_S + n/2, γ' = wt χ_T + n'/2. It compares the
entries of λ shifted by −wt χ_T with those of λ' shifted by −wt χ_S. If it holds, then −λ, −λ'
satisfy it on (S⁻, T) for n − γ, n' − γ', that is, for the inverse characters: shifted entries and
the signs of S are negated. Here S⁻ is S with all signs negated, and `toHCParam s l` is l read as a
parameter for the signs s. -/
theorem IsBlockRule.neg (h : IsBlockRule γ γ' l l') :
    IsBlockRule (card n - γ) (card n' - γ') (toHCParam (-s) (-l)) (toHCParam t (-l')) := by
  have hneg {ι : Type} (δ : ℤ) (m : ℕ) (f : ι → ℤ) :
      shiftedEntry ((m : ℤ) - δ) m (-f) = Neg.neg ∘ shiftedEntry δ m f := by
    funext i
    grind [shiftedEntry, Pi.neg_apply]
  have hblock (d : ℕ) : (doubledBlock d).image Neg.neg = doubledBlock d := by
    simpa [centredBlock] using image_neg_centredBlock 0 d
  have hgap : (toHCParam (-s) (-l)).HasGap (500 * (card n + card n') ^ 3) :=
    { h.hasGap_left.neg with gap := fun i j hij ↦ h.hasGap_left.neg.gap i j fun hs ↦ hij (congrArg
      Neg.neg hs) }
  refine ⟨hgap, h.hasGap_right.neg, ?_, ?_, ?_, ?_⟩
  all_goals simp only [toHCParam, hneg]
  · intro hle
    rw [← image_image, ← image_image, h.entries_of_le hle, image_union, hblock]
  · intro hle
    rw [← image_image, ← image_image, h.entries_of_ge hle, image_union, hblock]
  · intro c r heq hc
    simp [h.sign_of_neg c r (by simpa using heq) (by simpa using hc)]
  · intro c r heq hc
    simp [h.sign_of_pos c r (by simpa using heq) (by simpa using hc)]

end BlockRule

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Flip
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- Reversal of a pair. For spaces S, T of ranks n, m and characters a, b there is a complex c
such that (a) |c|² · N𝔪^(nm) = 1, with N𝔪 the number of elements of O_E/𝔪, and (b) for all
D, P, g, h the complex conjugate of θ^{S,T}_{a,b}[D,P](g,h) is c θ^{T,S}_{b,a}[D′,P′](h,gu).
Here D′ is the Fourier transform of D̄ for `New.Modulus.primAddChar`, P′ is the signed transpose
`New.flipPoly` of P̄ (the polynomial with conjugate coefficients) and u = `New.Modulus.flipScalar`,
placed at the finite places. -/
lemma Exchange.exists_conj_modKernel_eq_swap (a b : AutChar E) :
    ∃ c : ℂ,
      ‖c‖ ^ 2 * card 𝔪.ResidueRing ^ (card n * card m) = 1 ∧
      ∀ (D : Matrix m n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × m × n) ℂ)
        (g : G E s) (h : G E t),
        conj (modKernel S T a b 𝔪 D P g h) =
          c * modKernel T S b a 𝔪
            (matrixFourier 𝔪.primAddChar fun v : Matrix m n 𝔪.ResidueRing ↦ conj (D v))
            (flipPoly s t (P.map conj)) h (g * 𝔪.flipScalar n) := by
  -- Conjugation passes to `S.neg` (`exists_conj_modKernel_eq_mul_modKernel_neg`, at the cost of a
  -- phase `c` and of the factor `𝔪.normNegOne⁻¹` in `D`), and the flip comes back to `S` on the
  -- other side.
  obtain ⟨c, hc_norm, h_neg⟩ := exists_conj_modKernel_eq_mul_modKernel_neg S T
  -- `h_flip`: the flip of a pair for (S.neg, T) and the characters a⁻¹υⁿ, b⁻¹υᵐ, with the unit
  -- `normNegOne`.
  obtain ⟨C, hC_norm, h_flip⟩ :=
    𝔪.exists_modKernel_flip T S normNegOne star_normNegOne_mul_self S.neg rfl
      (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card m)
  refine ⟨c * C, by simp [hc_norm, hC_norm], fun D P g h ↦ ?_⟩
  -- In the Fourier transform substitute `v ↦ 𝔪.normNegOne⁻¹ • v`; the inverse of `normNegOne` is
  -- `-star normNegOne`.
  have h_ft : matrixFourier (𝔪.primAddChar.mulShift (𝔪.reduction (-(star normNegOne : (Ô E)ˣ))))
      (fun v ↦ conj (D (𝔪.normNegOne⁻¹ • v))) = matrixFourier 𝔪.primAddChar fun v ↦ conj (D v) := by
    ext ρ
    apply sum_equiv (MulAction.toPerm 𝔪.normNegOne⁻¹)
    simp [-map_neg]
    -- Termwise the characters agree: `𝔪.normNegOne⁻¹` is the class of `-star normNegOne`.
    exact fun v ↦ Or.inl rfl
  rw [h_neg a b 𝔪, h_flip, h_ft, mul_assoc]
  simp [inv_mul_cancel_comm]

end KernelFlip

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ThetaLiftConvergence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Growth of theta kernels and convergence of theta lifts

This file proves growth estimates for theta kernels `(g, h) ↦ θ (ω (g, h) φ)` on the product of
the adelic groups of two spaces `S` and `T`, for a representation `ω`, a functional `θ` and a
vector `φ`. Using reduction theory, it first bounds the norm of `ω (g₀, γ g)`, for fixed `g₀` and
a suitable rational translate `γ g`, by a power of the height `New.Space.height` of `g`. The lift
`New.Space.lift` of a function `y` integrates the kernel against `y g` over `[S] = Γ_S \ G_S`.
For `y` of rapid decay the lift converges, the lifts from `S` and from `T` are transposes of each
other, and the adjoint of the lift for the Petersson products is the descent.

## Main definitions and results

* `New.ThetaKernel.moderate_growth`: the kernel grows at most like a power of the heights
  `New.Space.height`.
* `New.ThetaKernel.integrable_theta_mul`, `New.ThetaKernel.liftBilin`,
  `New.ThetaKernel.exists_clm_lift`: for `y` of rapid decay (`New.Space.rapidFunctions`) the lift
  converges, is bilinear in `φ` and `y`, and is continuous in `φ`.
* `New.ThetaKernel.integral_mul_lift_eq_integral_mul_lift_swap`,
  `New.ThetaKernel.petersson_lift_eq_petersson_descent`: the lifts from `S` and from `T` are
  transposes of each other, and the descent is the adjoint of the lift.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.

## Relation to the literature

Known; see `Lib.Weil.DualPair.KernelDecay` for sources.
-/

noncomputable section

/-!
## Bounds on the operators of a theta kernel

Let `Θ` be a theta kernel (`New.ThetaKernel`) for spaces `S` and `V`, acting by ω on a Banach space.
-/

namespace New

/-! ## Convergence and adjointness of theta lifts of rapid functions -/

section Lift

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} {φ : X} {y : G E s → ℂ} {y' : G E t → ℂ}
  (K : ThetaKernel X S T)

namespace ThetaKernel

/-- The theta lift of an automorphic function `y` of rapid decay for `S` has moderate growth on the
group of `T`: its norm is at most a constant times a power of the height. -/
lemma isModerate_lift (hy : y ∈ S.rapidFunctions) : T.IsModerate (lift K φ y) := by
  -- The integrand is bounded by a constant times a power of the height of `h`, and the quotient
  -- `[S]` has finite volume.
  obtain ⟨C, A, h_bound⟩ : ∃ (C : ℝ) (A : ℕ), ∀ (ψ : X) (g : G E s) (h : G E t),
      ‖K.θ (K.ω (g, h) ψ) * y g‖ ≤ T.height h ^ A * |C| * ‖ψ‖ :=
    K.exists_norm_theta_mul_le hy
  refine ⟨S.quotMeasure.real Set.univ * |C| * ‖φ‖, A, fun h ↦ ?_⟩
  calc ‖lift K φ y h‖
      = ‖∫ g : G E s, K.θ (K.ω (g, h) φ) * y g ∂S.quotMeasure‖ := rfl
    _ ≤ T.height h ^ A * |C| * ‖φ‖ * S.quotMeasure.real Set.univ :=
        norm_integral_le_of_norm_le_const (.of_forall fun g ↦ h_bound φ g h)
    _ = S.quotMeasure.real Set.univ * |C| * ‖φ‖ * T.height h ^ A := by ring

/-- For y, y' automorphic of rapid decay on S, T, the Petersson product of y' with the lift of y
is linear in the datum. -/
lemma isLinearMap_petersson_lift (hy : y ∈ S.rapidFunctions) (hy' : y' ∈ T.rapidFunctions) :
    IsLinearMap ℂ fun φ : X ↦ T.petersson y' (lift K φ y) := by
  obtain ⟨L, hL⟩ : ∃ L : G E t → X →L[ℂ] ℂ, ∀ (φ : X) (h : G E t), lift K φ y h = L h φ :=
    K.exists_clm_lift hy
  obtain ⟨h_aut, h_decay⟩ := star_mem_rapidFunctions hy'
  have h_int (φ : X) : Integrable (fun h : G E t ↦ star (y' h) * L h φ) T.quotMeasure := by
    have h_rapid : T.IsRapid (lift K φ y * star y') := h_decay.mul (K.isModerate_lift hy)
    have h_cont : Continuous (lift K φ y * star y') := (K.continuous_lift hy).mul h_aut.continuous
    simpa only [← hL, mul_comm, Pi.mul_def, Pi.star_apply] using h_rapid.integrable h_cont
  refine ⟨fun φ φ' ↦ ?_, fun c φ ↦ ?_⟩
  · simpa only [petersson, hL, map_add, mul_add, starRingEnd_apply] using
      integral_add (h_int φ) (h_int φ')
  · simp only [petersson, hL, map_smul, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- On automorphic functions of rapid decay, the adjoint of the lift for the Petersson products is
the descent, which sends `y'` to the conjugate of the transposed lift of the conjugate of `y'`. -/
lemma petersson_lift_eq_petersson_descent (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ T.rapidFunctions) :
    T.petersson y' (lift K φ y) = S.petersson (star (lift K.swap φ (star y'))) y := by
  simpa only [petersson, starRingEnd_apply, Pi.star_apply, star_star, mul_comm (y _)] using
    K.integral_mul_lift_eq_integral_mul_lift_swap hy (star_mem_rapidFunctions hy')

end ThetaKernel

end Lift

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
-- module Solutions.GRHReadable.Lib.Weil.Lift
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

section Correspond

omit [CMType E] [WeilData E]

section

omit [DecidableEq n] [DecidableEq n']

/-- The correspondence of parameters is symmetric: if `l`, `l'` correspond for the signs `s`, `t`
and the weights `γ`, `γ'`, then `l'`, `l` correspond for `t`, `s` and `γ'`, `γ`. -/
theorem ParamsCorrespond.symm (h_corr : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond γ' γ l' l t s := fun w ↦ (h_corr w).symm

/-- If `l`, `l'` correspond for the signs `s`, `t` and the weights `γ`, `γ'`, then `-l`, `-l'`
correspond for the signs `-s`, `t` and the weights `card n - γ`, `card n' - γ'`. -/
theorem ParamsCorrespond.neg (h_corr : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond (card n - γ ·) (card n' - γ' ·) (-l) (-l') (-s) t := fun w ↦ (h_corr w).neg

end

end Correspond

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

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T) (e : GInf E s → ℂ)
  (e' : GInf E t → ℂ) {φ φ' : X}

variable {K e e'}

open _root_.MvPolynomial _root_.NumberField _root_.CompactlySupported in
/-- Let Φ be an edge e → e' for the real Weil representation of weights γ, γ'; that is, Φ is a half
edge e → e', and also conj e' → conj e with the groups exchanged. There is a linear form κ on
polynomials with the following property for all spaces S, T of signs s, t, all characters a, b of
these weights, all f in the finite part of `S.hom T` (spanned by the finite Heisenberg translates of
the vacuum), all polynomials P and all forms y, y' of types e, e'. With the theta kernel
`pairThetaKer S T a b`, the Petersson product of y' with the lift of y by v_P ⊗ f is κ(P) times that
with the lift by Φ ⊗ f, and likewise for the product of ȳ with the transposed lift of ȳ'. Here v_P
is the Fock vector of P, v ⊗ f is `integrated (S.hom T) v f`, the transposed lift is the lift for
`K.swap`, and ȳ is the complex conjugate of y. -/
lemma IsEdge.exists_petersson_lift_eq_mul [WeilData E] {γ γ' : InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))} (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) :
    ∃ κ : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ,
      ∀ {S : Space E n s} {T : Space E n' t} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
        (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ'] {f : 𝒮 (S.hom T)},
        f ∈ (S.hom T).finitePart →
        ∀ (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (y : S.Form e) (y' : T.Form e'),
        let K : ThetaKernel (𝒮 (S.hom T)) S T := pairThetaKer S T a b
        let φ : 𝒮 (S.hom T) :=
          integrated (S.hom T) (Fock.polyVector (realSigns E (homSigns s t)) P) f
        let φ₀ : 𝒮 (S.hom T) := integrated (S.hom T) Φ f
        T.petersson y' (lift K φ y) = κ P * T.petersson y' (lift K φ₀ y) ∧
        S.petersson (star y.val) (lift K.swap φ (star y'.val)) =
          κ P * S.petersson (star y.val) (lift K.swap φ₀ (star y'.val)) := by
  -- The lift by a monomial `m` is the convolution of the form `lift K φ₀ y` with a continuous
  -- function `α m` of compact support. As `y'` and that form have type `e'`, this scales their
  -- product by a number `c m`. Extend these numbers linearly.
  have he' : IsCuspKernel 0 e' := by simpa using hΦ.swapped.isCuspKernel_source.star
  have h_conv (m : InfinitePlace E × n' × n →₀ ℕ) : ∃ α : C_c(GInf E t, ℂ),
      ∀ {V : Space E (n' × n) (homSigns s t)} {S : Space E n s} {T : Space E n' t} {y : G E s → ℂ}
        {f : 𝒮 V} (Θ : ThetaKernel (𝒮 V) S T), Θ.HasRealPart (realPairWeil γ γ') → S.IsForm e y →
        lift Θ (integrated V (Fock.polyVector (realSigns E (homSigns s t)) (monomial m 1)) f) y =
          realConv α (lift Θ (integrated V Φ f) y) :=
    hΦ.exists_lift_eq_realConv _ ⟨monomial m 1, rfl⟩
  choose α hα using h_conv
  let c (m : InfinitePlace E × n' × n →₀ ℕ) : ℂ := ∫ x : GInf E t, α m x * (conj (e' x) / e' 1)
  let κ : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ := (basisMonomials _ ℂ).constr ℂ c
  refine ⟨κ, fun {S T ψ ψ'} a b _ _ f hf P y y' ↦ ?_⟩
  intro K φ φ₀
  obtain ⟨hy, h_form⟩ : y.val ∈ S.rapidFunctions ∧ T.IsForm e' (lift K φ₀ y) :=
    (hΦ.isArrow a b hf).left y
  have hy' : y'.val ∈ T.rapidFunctions := y'.prop.mem_rapidFunctions he'
  let L : MvPolynomial (InfinitePlace E × n' × n) ℂ →ₗ[ℂ] ℂ :=
    (K.isLinearMap_petersson_lift hy hy').mk' _ ∘ₗ ((integrated (S.hom T)).flip f).toLinearMap ∘ₗ
      Fock.polyVector _
  have h_L (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
      L Q = T.petersson y' (lift K (integrated (S.hom T) (Fock.polyVector _ Q) f) y) := rfl
  have h_monomial (m : InfinitePlace E × n' × n →₀ ℕ) :
      L (monomial m 1) = c m * T.petersson y' (lift K φ₀ y) := by
    -- convolve with `α m`, then move the real translation to `y'`
    rw [h_L, hα m K (pairWeil_integrated S T a b) y.prop, petersson_realConv_right
      h_form.isBoundedMeasurable (α m).integrable y'.prop.isBoundedMeasurable]
    simp only [c, ← MeasureTheory.integral_mul_const, y'.prop.petersson_real_translate he' h_form,
      mul_assoc]
  have h_eq : L = κ.smulRight (T.petersson y' (lift K φ₀ y)) := (basisMonomials _ ℂ).ext fun m ↦ by
    rw [smulRight_apply, Module.Basis.constr_basis, coe_basisMonomials, h_monomial, smul_eq_mul]
  have h_lift : T.petersson y' (lift K φ y) = κ P * T.petersson y' (lift K φ₀ y) := by
    rw [← h_L, h_eq, LinearMap.smulRight_apply, smul_eq_mul]
  -- Lift and transposed lift give the same integral.
  have h_transpose (χ : 𝒮 (S.hom T)) :
      S.petersson (star y.val) (lift K.swap χ (star y'.val)) = T.petersson y' (lift K χ y) := by
    simpa only [petersson, starRingEnd_apply, Pi.star_apply, star_star] using
      (K.integral_mul_lift_eq_integral_mul_lift_swap hy (star_mem_rapidFunctions hy')).symm
  exact ⟨h_lift, by rw [h_transpose, h_transpose, h_lift]⟩

namespace IsArrow

/-- If φ is an arrow e → e' and, for the swapped kernel, an arrow between the conjugate types, then
⟨L_φ y, x⟩ = ⟨y, conj(Lᵗ_φ conj(x))⟩, where L_φ is the lift and Lᵗ_φ the transposed lift by φ. So
the adjoint of the lift is the descent x ↦ conj(Lᵗ_φ conj(x)). -/
lemma inner_formLift_adjoint (hφ : IsArrow K e e' φ) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ}
    (h_swap : IsArrow K.swap ε' ε φ) (hε' : ε' = star e') (he : e = star ε) (x : T.Form e')
    (y : S.Form e) :
    ⟪formLift K e e' φ y, x⟫_ℂ = ⟪y, conjForm he (formLift K.swap ε' ε φ (conjForm hε' x))⟫_ℂ := by
  have hx_conj : star x.val ∈ T.rapidFunctions := (h_swap (conjForm hε' x)).left
  have h_descent : (conjForm he (formLift K.swap ε' ε φ (conjForm hε' x))).val =
      star (lift K.swap φ (star x.val)) := congrArg star (h_swap.coe_formLift (conjForm hε' x))
  rw [inner_eq_petersson, inner_eq_petersson, hφ.coe_formLift, h_descent, ← conj_petersson,
    K.petersson_lift_eq_petersson_descent (hφ y).left
      (by simpa using star_mem_rapidFunctions hx_conj), conj_petersson]

end IsArrow

end Arrow

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Seesaw
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts for families of characters over a real edge and the seesaw of periods

This file constructs theta lifts between two unitary groups for a whole family of characters at
once. For hermitian spaces `S`, `T` and characters `a`, `b` of the norm-one adeles,
`New.pairWeil S T a b` is the Weil representation of the pair. `New.modDatum` is a datum given by a
Fock vector at infinity and a function modulo `𝔪`, and a "type" is a kernel on the real points that
cuts out a space of forms.

## Main definitions and results

* `New.Exchange.modLift`, `New.Exchange.modTransposedLift`: the lift of forms from `S` to `T` and
  the transposed lift back.
* `New.Exchange.IsConjKernelPair`, `New.Exchange.IsEdgeFamily`: a pair of conjugate cuspidal types;
  a family of characters with common weights for which two such pairs and a polynomial form a real
  edge (`New.IsEdge`). `New.Exchange.isEdgeFamily_of_paramsCorrespond` produces edges from
  corresponding parameters.
* `New.Exchange.pairLift`, `New.Exchange.pairTransposedLift`, `New.Exchange.IsPairEdge`: lift,
  transposed lift and edge when the two characters of the pair are given separately. `IsPairEdge`
  has one type on each group and lets the two characters have different tame parts.
* `New.Exchange.IsEdgeFamily.exists_lift_eq_realConv`,
  `New.Exchange.IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift`: replacing the
  polynomial of the edge by another one changes the lift by right convolution with a continuous
  compactly supported function on the real points; the Petersson product of a form with this lift is
  a constant times that of its transposed lift. The function and the constant do not depend on the
  finite data.
* `New.Space.periodPairing`: the bilinear period `∫ M z * f z * y (j z * r)` of a form `f` on `S`
  and a form `y` on `T`, for a moderate weight with function `M` and map `j` and a real point `r`.
* `New.Exchange.seesaw_periods`: suppose the theta kernels of two pairs agree up to moderate weights
  on a spanning set of polynomials (`New.Exchange.IsSeesawMatched`). Then proportionality to a fixed
  vector passes from the periods of lifts (`New.Exchange.modLift`) to the periods of transposed
  lifts (`New.Exchange.modTransposedLift`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places (s the signs) and 1 at the finite places.
* `New.IsEdge`: a relation between kernels e, e' on the two real groups and a Fock vector Φ. The
  kernel e is a cusp kernel and the doubling zeta integral of Φ against ē is not zero. For a form of
  type e, the lift with Φ is a form of type e' if it has a level, and for a polynomial v the lift
  with v is the convolution of the lift with Φ by some α ∈ C_c. The same holds with the groups
  exchanged and the kernels ē', ē.
* `New.IsArrow`: the datum φ is an arrow e → e' for the theta kernel K if forms of type e on S are
  rapid and their lifts by φ are forms of type e' on T.
* `New.Space.Form`: `S.Form e` is the space of bounded automorphic functions on the group of `S`
  that right convolution with `e` fixes (when `e` is integrable).
* `New.modKernel`: the theta kernel of the datum `New.modDatum` made of the Fock vector of a
  polynomial and a function on matrices modulo `𝔪`. Along an edge the lift and the transposed lift
  integrate a form against this kernel, in the first and in the second variable.

## Relation to the literature

Known result: Seesaw identity for periods of theta lifts. Here the statement holds for two unitary
pairs whose kernels agree up to moderate factors for a spanning set of Fock polynomials. Both pairs
carry edge families (`IsEdgeFamily`), and the data are taken modulo an ideal. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, then so
are those of the transposed lift. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic
forms of several variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

See also `Lib.Weil.Lift`.
-/

noncomputable section

namespace New.Exchange

open _root_.NumberField _root_.CompactlySupported _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  (l : InfinitePlace E → n → ℤ) (s : n → ℤˣ) {s' : n' → ℤˣ}

variable {l} {l' : InfinitePlace E → n' → ℤ} {s} (S : Space E n s) (T : Space E n' s')
  (a : ∀ (n : Type) [Fintype n], AutChar E)
  {𝔪 : Modulus E} (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)

variable {S T P Ψ} {I : Type*} (a : I → ∀ (n : Type) [Fintype n], AutChar E)
  (k : Bool → GInf E s → ℂ) (k' : Bool → GInf E s' → ℂ)

/-- Suppose the parameters `negIf d l`, `negIf d l'` (that is `±l`, `±l'`, with the sign `-` for
`d = true`) correspond for the weights `γ`, `γ'` (`New.ParamsCorrespond`). Suppose the characters
`a i n` have the weight `γ`, the characters `a i n'` have the weight `γ'`, and both have the tame
part `ψ i`. Then the `a i` form an edge family: the types are the kernels of `±l`, `±l'`, and the
polynomial is the product over the infinite places of chosen joint harmonics. -/
theorem isEdgeFamily_of_paramsCorrespond [Nonempty n] [Nonempty n'] {γ γ' : InfinitePlace E → ℤ}
    {ψ : I → (w : FinPlace E) → MulChar (ResField w) ℂ} (d : Bool)
    (hγ : ∀ i : I, (a i n).HasWeight γ (ψ i)) (hγ' : ∀ i : I, (a i n').HasWeight γ' (ψ i))
    (h_corr : ParamsCorrespond γ γ' (negIf d l) (negIf d l') s s') :
    IsEdgeFamily a (kernelPair l s) (kernelPair l' s') d
      (jointHarmonic γ γ' (negIf d l) (negIf d l') s s') := by
  have h_gap (w : InfinitePlace E) : (toHCParam s (negIf d l w)).HasLargeGap 0 := by
    -- matching gives the gap for the negative of this parameter
    simpa [HCParam.HasLargeGap] using ((h_corr.isMatch w).swap.hasLargeGap (Nat.zero_le _)).neg
  have h_gap' (w : InfinitePlace E) : (toHCParam s' (negIf d l' w)).HasLargeGap 0 :=
    (h_corr.isMatch w).hasLargeGap (Nat.zero_le _)
  exact ⟨isConjKernelPair_kernelPair h_gap, isConjKernelPair_kernelPair h_gap', γ, γ', ψ, hγ, hγ',
    h_corr.isEdge_jointHarmonic⟩

/-! ### Pairs with two separately given characters -/

section Pair

variable {a b : I → AutChar E} {e : GInf E s → ℂ} {e' : GInf E s' → ℂ}

/-- An edge family (`New.Exchange.IsEdgeFamily`) of characters `c` with polynomial `P` is an edge
(`New.Exchange.IsPairEdge`) between `k d` and `k' d` for the characters that `c` attaches to the
index types `n`, `n'`. -/
lemma IsEdgeFamily.isPairEdge {c : I → ∀ (m : Type) [Fintype m], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    (hP : IsEdgeFamily c k k' d P) :
    IsPairEdge (fun i : I ↦ c i n) (fun i : I ↦ c i n') (k d) (k' d) P :=
  have ⟨_, _, γ, γ', ψ, hγ, hγ', h_edge⟩ := hP
  ⟨γ, γ', fun i ↦ ⟨ψ i, hγ i⟩, fun i ↦ ⟨ψ i, hγ' i⟩, h_edge⟩

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `e` to forms of type `e'`, and its
transposed lift takes forms of the conjugate type of `e'` to the conjugate type of `e`. -/
lemma IsPairEdge.isArrow (hP : IsPairEdge a b e e' P) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) ∧
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  obtain ⟨γ, γ', ha, hb, h_edge⟩ := hP
  -- the weights of `a i` and `b i` are used as instances
  obtain ⟨ψ, hψ⟩ := ha i
  obtain ⟨ψ', hψ'⟩ := hb i
  exact h_edge.isArrow (a i) (b i) (schrodingerOp_mem_finitePart _ _)

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `e` on `S` to forms of type `e'`
on `T`. -/
lemma IsPairEdge.isArrow_lift (hP : IsPairEdge a b e e' P) (S : Space E n s) (T : Space E n' s')
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  (hP.isArrow i).left

/-- Along an edge from `e` to `e'`, the transposed lift by the datum of `P` and `Ψ` takes forms of
the conjugate type of `e'` on `T` to forms of the conjugate type of `e` on `S`. -/
lemma IsPairEdge.isArrow_swap_star (hP : IsPairEdge a b e e' P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  (hP.isArrow i).right

end Pair

/-! ### Lifts along an edge family -/

variable {a k k'} {d : Bool}

/-- Along an edge, the datum with the Fock vector of `P` at infinity and any finite part `Ψ` modulo
`𝔪` lifts forms of type `k d` on `S` to forms of type `k' d` on `T` (see `New.IsArrow`). -/
theorem IsEdgeFamily.isArrow_lift (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')) (k d) (k' d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  hP.isPairEdge.isArrow_lift S T Ψ i

/-- Along an edge, the transposed lift by the datum of `P` and `Ψ` takes forms of the conjugate type
`k' (!d)` on `T` to forms of type `k (!d)` on `S` (see `New.IsArrow`). -/
theorem IsEdgeFamily.isArrow_swap (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')).swap (k' !d) (k !d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  have ⟨hk, hk', _⟩ := hP
  -- The types `k (!d)` and `k' (!d)` are the conjugates of `k d` and `k' d`.
  simpa only [(hk d).right, (hk' d).right] using hP.isPairEdge.isArrow_swap_star S T Ψ i

/-- Let `a` be an edge family (`IsEdgeFamily a k k' d P`: characters `a i` over one real edge with
cuspidal types `k`, `k'`) and let `Q` be any polynomial. Then there is one `κ` that works for all
`i`, spaces `S`, `T`, modulus `𝔪`, functions `x` on residue matrices, and forms `y : S.Form (k !d)`,
`z : T.Form (k' !d)`. Take the Petersson product on `T` of `z` with the conjugate of the theta lift
of `star y`, whose kernel is `pairThetaKer` for `a i` and whose datum is `modDatum` of `x` and the
Fock vector of `Q`. It equals `κ` times the inner product of `modTransposedLift` of `z` (formed with
`P`, `x`) with `y`. -/
theorem IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift (h : IsEdgeFamily a k k' d P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ κ : ℂ, ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (x : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form (k !d)) (z : T.Form (k' !d)),
      T.petersson z.val (star (lift (pairThetaKer S T (a i n) (a i n'))
          (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) Q)) (star y.val))) =
        κ * inner ℂ (modTransposedLift S T (a i) P x (k' !d) (k !d) z) y := by
  -- Conjugate the identity of `IsEdge.exists_petersson_lift_eq_mul` for the conjugate forms, and
  -- pass from the lift with `P` to its adjoint.
  have ⟨hk, hk', γ, γ', ψ, hγ, hγ', h_edge⟩ := h
  obtain ⟨κ, hκ⟩ := h_edge.exists_petersson_lift_eq_mul
  refine ⟨star (κ Q), fun i S T 𝔪 x y z ↦ ?_⟩
  have ⟨hk_star, hk'_star⟩ : k (!d) = star (k d) ∧ k' (!d) = star (k' d) :=
    ⟨(hk d).right, (hk' d).right⟩
  let y' : S.Form (k d) := conjForm (eq_star_of_eq_star hk_star) y
  let z' : T.Form (k' d) := conjForm (eq_star_of_eq_star hk'_star) z
  let w : T.Form (k' !d) := conjForm hk'_star (modLift S T (a i) P x (k d) (k' d) y')
  let liftBy (R : MvPolynomial (InfinitePlace E × n' × n) ℂ) : G E s' → ℂ :=
    lift (pairThetaKer S T (a i n) (a i n'))
      (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) R)) y'
  have h_adj : inner ℂ (modTransposedLift S T (a i) P x (k' !d) (k !d) z) y = T.petersson z w :=
    (h.isArrow_swap S T x i).inner_formLift_adjoint (h.isArrow_lift S T x i)
      (eq_star_of_eq_star hk_star) hk'_star y z
  have h_conj (F : G E s' → ℂ) : T.petersson z.val (star F) = star (T.petersson z' F) := by
    simp [z', petersson, ← integral_conj]
  have h_w : w.val = star (liftBy P) := congrArg star ((h.isArrow_lift S T x i).coe_formLift y')
  have h_scale : T.petersson z' (liftBy Q) = κ Q * T.petersson z' (liftBy P) :=
    (hκ (a i n) (a i n') (schrodingerOp_mem_finitePart _ _) Q y' z').1
  change T.petersson z.val (star (liftBy Q)) = _
  rw [h_adj, h_w, h_conj, h_conj, h_scale, star_mul']

end New.Exchange

/-! ## Periods of two forms and the seesaw between lift and transposed lift -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.InsertBlock
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Inserting a block into a parameter

The parameters of all chains and grids of spaces are built in one way. There are a stem and a finite
set C of centres, each with a length and a kind, down or up. For B ⊆ C the vector λ⁺_B consists of
the stem and the blocks c + [l_c], c ∈ B, and the sign of an entry is −1 to the power of the number
of centres outside B that are down and above it or up and below it. The parameter λ_B is λ⁺_B
lowered by ½ or by 0, as the parity of the rank requires. Everything is at one infinite place, and
entries are doubled.

* `New.CentreSystem`, `New.CentreSystem.IsSeparated`, `New.CentreSystem.IsParam`: the data, the
  conditions on parities and distances, and the parameter λ_B on a space with these signs, up to a
  common sign σ.
* `New.CentreSystem.IsParam.isBlockRule_insert_of_down`,
  `New.CentreSystem.IsParam.isBlockRule_neg_insert_of_up`: the parameters before and after the
  insertion of a block correspond (`New.IsBlockRule`): the parameters themselves for a down centre,
  their negatives for an up centre.

Notions from other files:
* `HCParam s`: integer vectors l = 2λ indexed by the coordinates of a space with signs s.
* `HCParam.HasGap l h`: the entries of λ are distinct and lie in (n − 1)/2 + ℤ, n the rank, and
  entries at coordinates of opposite signs are at least h apart.
* `centredBlock e d`: the doubled entries of e + [d], where [d] = ((d−1)/2, (d−3)/2, …, (1−d)/2).
* `IsBlockRule γ γ' l l'`, for spaces of ranks n, n': both parameters have a large gap; after
  shifting λ by n'/2 − γ' and λ' by n/2 − γ, the longer one is the shorter one together with a block
  centred at 0; and the two coordinates of a common shifted entry have equal signs if the entry is
  positive and opposite signs if it is negative.
-/

namespace New

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset

namespace CentreSystem

variable {ι : Type} [DecidableEq ι] {X : CentreSystem ι} {h : ℕ} {B : Finset ι} {c : ι} {y : ℤ}

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {l : HCParam s} {l' : HCParam t} {σ : ℤˣ}

/-- If l lists 2λ_B on the space with signs s and common sign σ, then it lists 2λ_B on the opposite
space, with signs −s and common sign −σ (`toHCParam (-s) l` is l, read for the signs −s). -/
lemma IsParam.neg_signs (hl : X.IsParam B σ l) : X.IsParam B (-σ) (toHCParam (-s) l) where
  card_eq := hl.card_eq
  image_eq := hl.image_eq
  sign_eq x := by rw [Pi.neg_apply, hl.sign_eq, neg_mul]

end CentreSystem

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Parameters
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.BlockIndex end GRHReadable.New.BlockIndex
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Index sets, signs and parameters of the grids; the parameters of every step correspond

Two grids of unitary groups, `Y` and `Ỹ`, with nodes `(i, j)`, are treated together by a flag `z`
(`false` for `Y`, `true` for `Ỹ`). A node has a base block of `r` (in `Ỹ`, `r + 1`) indices, `i`
added blocks of one kind and `j` of another (`New.BlockIndex`). For `z = false` the node `(i, j)` is
`Y^i_j` with its parameter. For `z = true` it is `Ỹ^j_i` with the negative of its parameter, so that
one formula serves both grids. An offset `o` shifts the second kind of block; the grids have
`o = 0`, and the nodes with `i = 0` are the intervals `[o + 1, o + j]` of the triangles.

* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: index set, signs and doubled
  parameter of a node.
* `New.Data.gridDiagEquiv`: at `(j, j)`, `j ≤ m`, `Ỹ` is `Y` plus one vector of sign `(-1)^j`.
* `New.Data.gridParam_interlace`: at the node `(m, m)` the parameter of `Y` and that of `Ỹ`
  (`-gridParam true`) interlace.
* `New.Data.gridCentres`, `New.Data.isParam_gridParam`: the parameter of a node consists of a stem
  and the blocks of a set of centres (`New.CentreSystem`).
* `New.Data.paramsCorrespond_grid_succ_left`, `New.Data.paramsCorrespond_grid_succ_right`,
  `New.Data.paramsCorrespond_leftPair`: each step inserts a block, so the parameters correspond
  (`New.ParamsCorrespond`).

Notions from other files:
* `New.Data`: the admissible data `D`, with `m` (even) lifts, the rank `r` (odd), `k = r + 1 - m`,
  `t = 5 r`, the gap `Δ = D.gap = 2 halfGap` and the set `D.Φ` of infinite places.
* `New.Data.RowIndex`: an index set with `r` elements, numbered by `New.Data.basisNumber`.
* `New.Data.liftWeight`: the centre `w_j = κ_j = κ + (j + 1/2) Δ` at an infinite place, with
  `κ = D.weight`, the gap `Δ = D.gap` and `Δ / 2 = D.halfGap`.
* `New.Data.targetParameter`: the target parameter, the vector
  `λ^Y = ([k - 1]; -κ_{1/2}, -κ_{3/2}, …)`, with entries numbered from `0`; the entry `r` is
  `-κ_{m+1/2}`.
* `New.ParamsCorrespond γ γ' l l' s s'`: at each infinite place, the doubled parameters `l` (signs
  `s`) and `l'` (signs `s'`) satisfy the block rule (`New.IsBlockRule`) for the weights `γ`, `γ'`.
-/

noncomputable section

namespace New.Data

open _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.BlockIndex _root_.GRHReadable.New.Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

/-! ### Ranks and numbers of negative signs -/

/-! ### Gaps, interlacing and sizes of the parameters -/

local grind_pattern liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-! ### The centres of a grid and the blocks of its nodes -/

/-- The node `(i, j + 1)` with offset `o` has the centres of the node `(i, j)` with offset `o + 1`
and the down centre `o`. -/
lemma gridBlocks_succ_right_eq_insert_first (o i j : ℕ) :
    gridBlocks o i (j + 1) = insert (.inr o) (gridBlocks (o + 1) i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

end Nodes

/-- Adding the first block of an interval, for `i + j < m`: the node `(0, j)` with offset `i + 1`
and the node `(0, j + 1)` with offset `i` have corresponding negated parameters: at each infinite
place they satisfy the block rule `IsBlockRule` for the weight that is, at each end, the rank `N`
minus `D.gridWeight (!z) i`. -/
lemma paramsCorrespond_neg_gridParam_insert_first {j : ℕ} {P : Parameters} (D : Data P) {z : Bool}
    {i : ℕ} (hij : i + j < D.m) :
    ParamsCorrespond
      (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
      (fun τ : D.Φ ↦
        card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
      (-D.gridParam z (i + 1) 0 j) (-D.gridParam z i 0 (j + 1))
      (D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) := by
  -- The signs at the offsets `i + 1` and `i` carry opposite common factors. So insert the block of
  -- `-w_(i+1)` on the opposite of the smaller space, and negate.
  suffices h_opposite : ParamsCorrespond (D.gridWeight (!z) i (D.GridIndex z 0 j))
      (D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)))
      (D.gridParam z (i + 1) 0 j) (D.gridParam z i 0 (j + 1))
      (-D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) by
    simpa only [neg_neg] using h_opposite.neg
  intro τ
  have h_small : (D.gridCentres τ z).IsParam (gridBlocks (i + 1) 0 j) ((-1) ^ i)
      (toHCParam (-D.gridSigns z (i + 1) 0 j) (D.gridParam z (i + 1) 0 j τ)) := by
    simpa only [pow_succ, mul_neg_one, neg_neg] using
      (D.isParam_gridParam τ z (o := i + 1) (j := j) (by omega) (.inr rfl)).neg_signs
  have h_large : (D.gridCentres τ z).IsParam (gridBlocks i 0 (j + 1)) ((-1) ^ i)
      (D.gridParam z i 0 (j + 1) τ) := D.isParam_gridParam τ z (by omega) (.inr rfl)
  have h_centre : .inr i ∈ (D.gridCentres τ z).centres :=
    inr_mem_disjSum.2 (mem_range.2 (by omega))
  rw [gridWeight_not, gridWeight_not]
  exact h_small.isBlockRule_insert_of_down h_large
    (gridBlocks_succ_right_eq_insert_first i 0 j) (D.isSeparated_gridCentres τ z)
    (D.gridBlocks_subset τ z D.m.zero_le (by omega)) h_centre (by simp [gridBlocks])
    (D.mul_card_gridIndex_add_pow_three_le D.m.zero_le (by omega) D.m.zero_le (by omega)) rfl

/-- Adding or removing the first block of an interval, for `i + j < m`: the negated parameters of
the node `(0, j)` with offset `i + 1` and of the node `(0, j + 1)` with offset `i` correspond, in
both directions. -/
lemma paramsCorrespond_leftPair {j : ℕ} {P : Parameters} (D : Data P) {i : ℕ} (z : Bool)
    (hij : i + j < D.m) :
    ParamsCorrespond
        (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
        (fun τ : D.Φ ↦
          card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
        (-D.gridParam z (i + 1) 0 j) (-D.gridParam z i 0 (j + 1))
        (D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) ∧
      ParamsCorrespond
        (fun τ : D.Φ ↦
          card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
        (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
        (-D.gridParam z i 0 (j + 1)) (-D.gridParam z (i + 1) 0 j)
        (D.gridSigns z i 0 (j + 1)) (D.gridSigns z (i + 1) 0 j) :=
  ⟨D.paramsCorrespond_neg_gridParam_insert_first hij,
    (D.paramsCorrespond_neg_gridParam_insert_first hij).symm⟩

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.HeckeValues.TwistedRatio
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The algebraic part as a Hecke L-value, and products of L-values of twists

Let `p = (ν, z)` be a critical pair and `ϑ` a tame character of modulus `Q`. For the statements on
`algPart` and `integralAlgebraicPart` assume `z ≥ 2` and fix an index set with `2 z` elements
(`New.Data.CriticalPair.HasLiftRank`). The number `New.Data.CriticalPair.algPart` is the normalised
squared norm of the lift `New.Data.CriticalPair.trivialLift` of `ν ϑ`. It is positive and equals a
constant independent of `ϑ` times an `L`-value of `ν ϑ`, so the ratio of the absolute values of the
twisted and untwisted `L`-values, which is nonzero, is a ratio of values of `algPart`.

## Main definitions and results

* `New.Data.CriticalPair.algPart_pos`, `New.Data.CriticalPair.exists_ne_zero_algPart_eq_mul_L`: the
  number `New.Data.CriticalPair.algPart` is positive, and it is a nonzero constant independent of
  `ϑ` times an `L`-value of `ν ϑ`. `New.Data.CriticalPair.exists_algPart_eq_mul_L` states the value
  with the positivity.
* `New.Data.CriticalPair.ratio_eq_algPart_div`: the ratio `New.Data.CriticalPair.ratio` of the
  absolute values of twisted and untwisted `L`-values is a ratio of values of `algPart`.
* `New.Data.CriticalPair.exists_integralAlgebraicPart_eq_mul_L`,
  `New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`: the same value and ratio for the
  multiple `New.Data.CriticalPair.integralAlgebraicPart`, with the `L`-value of `(ν ϑ)⁻¹`.
* `New.Data.CriticalPair.exists_ofAlgForm_trivialLift_eq_smul_lift`,
  `New.Data.CriticalPair.formAction_trivialLift`: the lift is a nonzero multiple of the theta lift
  of the constant function `1`, and the finite group of rank one at the chosen places fixes it.
* `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`: the product `New.Exchange.lValueProd` of
  squared L-values for the twist is the untwisted one times a power of the norm of `Q` and the
  squared ratios at `1, …, p.z`.

Notions from other files:
* `New.Data.CriticalPair`: a critical pair `p = (ν, z)`, of an integer `1 ≤ z ≤ D.t` and a character
  `ν` of U(1)(𝔸) of weight `-c` with `z ≤ c ≤ 4 D.b`, whose tame part is supported on the chosen
  places (`New.Data.IsChosen`).
* `New.Data.TameChar`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame part supported on a finite
  set `Q` of places; `ϑ.normQ` is the product `N(Q)` of the norms of the places of `Q`.
* `New.AutChar.L`: `ν.L S` is the `L`-function of `x ↦ ν (x / x̄)` without the Euler factors at `S`
  and at the conjugates of the places of `S`, as an Euler product at real points `s > 1` and as
  its limit from the right at `s = 1`.
* `New.Data.CriticalPair.lValueData`: the data (`New.LValueData`) of the theta lift from U(1) to the
  definite `U(2 z)` for the character `ν ϑ`.
* `New.Data.CriticalPair.trivialLift`: the lift of `ν ϑ`, a nonzero multiple of the unscaled lift
  `New.LValueData.trivialLift`, which is the sum of the theta kernels over the classes of U(1).
* `New.Data.CriticalPair.algPart`: the number `‖φ‖ ^ 2 / N(Q) ^ (2 z - 1)`, where `φ` is the lift of
  `ν ϑ`; `integralAlgebraicPart` is a multiple of it by a natural number that does not depend on
  `ϑ`.

## Relation to the literature

Known; see `Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

/-!
## The algebraic part as a multiple of a Hecke L-value

Fix an index set `n` with `2 z` elements, where `z ≥ 2` (`New.Data.CriticalPair.HasLiftRank`).
`TameChar.one` is the trivial character, with `Q = ∅`.
-/

namespace New.Data.CriticalPair

open _root_.Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

lemma one_le_cast_z (p : D.CriticalPair) : (1 : ℝ) ≤ p.z := mod_cast p.z_mem.left

/-- The weight `-c` of the character `ν` of a pair `p = (ν, z)`, that is, the function
`v ↦ -(p.negWeight v)` on `D.Φ` with `c = p.negWeight`, is not zero, as `1 ≤ z ≤ c(v)` for every
`v`. -/
lemma neg_negWeight_ne_zero (p : D.CriticalPair) : (fun v : D.Φ ↦ -(p.negWeight v : ℤ)) ≠ 0 := by
  refine Function.ne_iff.2 ⟨1, ?_⟩
  simpa [Nat.one_le_iff_ne_zero] using p.z_mem.left.trans (p.le_negWeight 1)

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s` of
the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of `ν⁻¹` is nonzero. -/
lemma ratio_ne_zero (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) : p.ratio ϑ s ≠ 0 := by
  -- The weight `-c` of `ν` is not zero and `ϑ` has weight zero, so neither `L`-value vanishes.
  have h_num : (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z ≠ 0 := by
    refine (p.hasWeight.mul (ϑ.hasWeight.zpow s)).inv.L_ne_zero
      (D.finite_isChosen.union ϑ.Q.finite_toSet) ?_ p.one_le_cast_z
    simpa using p.neg_negWeight_ne_zero
  have h_den : p.character⁻¹.L {w | D.IsChosen w} p.z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero D.finite_isChosen (neg_ne_zero.2 p.neg_negWeight_ne_zero)
      p.one_le_cast_z
  simpa [ratio] using And.intro h_num h_den

end New.Data.CriticalPair

/-!
## Products of squared L-values of a twist

The section opens with `New.Data.IsRegularFamily.heightLe_of_eq_zpow_mul`: for a family of twists
with `IsRegularFamily`, a bound on the height of a family of numbers survives multiplication by
powers of the norms of the moduli, such as the power in
`New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`.
-/

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange

variable {P : Parameters} {D : Data P}

/-- No place of the modulus `Q` of a tame character `ϑ` is a chosen place. -/
lemma TameChar.disjoint_isChosen_Q (ϑ : D.TameChar) :
    Disjoint {w : FinPlace D.E | D.IsChosen w} (ϑ.Q : Set (FinPlace D.E)) := by
  refine Set.disjoint_right.2 fun w hw ↦ ?_
  exact (D.normQ_mem_and_notMem_of_mem_Q ϑ (Or.inl hw)).right.left

/-- For `1 ≤ z ≤ p.z`, the ratio of the pair `p.lowerPoint z = (ν, z)` at a tame character `ϑ` and
a sign `s` is the quotient of the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of
`ν⁻¹`. -/
lemma CriticalPair.ratio_lowerPoint (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) {z : ℕ}
    (hz : z ∈ Icc 1 p.z) :
    (p.lowerPoint z).ratio ϑ s =
      ‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) z‖ /
        ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z‖ := by
  simp only [ratio, lowerPoint, inf_of_le_left (mem_Icc.1 hz).right,
    sup_of_le_right (mem_Icc.1 hz).left]

/-- Let `p` be a pair with character `ν`, let `ϑ` be a tame character of modulus `Q` and `s` a sign.
Recall `lValueProd S χ e = ∏_{w ∈ S} q_w ^ e ^ 2 * ∏_{1 ≤ z ≤ e} |L^S(z, χ)| ^ 2`. This product up
to `p.z` for `(ν ϑ ^ s)⁻¹`, away from the chosen places and `Q`, equals a product of three factors.
The first is `ϑ.normQ ^ p.z ^ 2`. The second is the product for `ν⁻¹`, away from the chosen places.
The third is the product of the squares of the ratios `|L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|` of the
pairs `p.lowerPoint z = (ν, z)` for `1 ≤ z ≤ p.z`. -/
lemma CriticalPair.lValueProd_eq_mul_prod_ratio_sq (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹ p.z
      =
      ϑ.normQ ^ p.z ^ 2 *
        (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
          ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) := by
  have h_norm : ∏ᶠ w ∈ {w | D.IsChosen w} ∪ (ϑ.Q : Set (FinPlace D.E)), FinPlace.q w =
      (∏ᶠ w ∈ {w | D.IsChosen w}, FinPlace.q w) * ϑ.normQ := by
    rw [finprod_mem_union ϑ.disjoint_isChosen_Q D.finite_isChosen ϑ.Q.finite_toSet,
      finprod_mem_coe_finset]
  have h_factor (z : ℕ) (hz : z ∈ Icc 1 p.z) :
      (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) z‖ : ℂ) ^ 2 =
        ‖p.character⁻¹.L {w | D.IsChosen w} z‖ ^ 2 * (p.lowerPoint z).ratio ϑ s ^ 2 := by
    -- As the ratio is not zero, neither is its denominator.
    have h_ratio : (p.lowerPoint z).ratio ϑ s ≠ 0 := (p.lowerPoint z).ratio_ne_zero ϑ s
    rw [p.ratio_lowerPoint s ϑ hz] at h_ratio ⊢
    rw [← mul_pow, mul_div_cancel₀ _ (div_ne_zero_iff.1 h_ratio).right]
  rw [lValueProd, lValueProd, h_norm]
  push_cast [prod_congr rfl h_factor, prod_mul_distrib]
  ring

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.Moduli
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ratios of Hecke values and heights of functions of the twist

This file treats functions of an `m`-fold twist `ϑ` with modulus Q. Here `ϖ` generates the product
of the chosen places, and `D.twistModulus ϑ e` is the modulus `ϖ ^ e Q`, with exponent e at the
chosen places and 1 at the places of Q. It defines the ratios of Hecke values and the absolute
value of a function of the twist up to a constant and a power of the norm of Q. Heights are
stated with `New.HeightLe c y`: the family y, indexed by the ι : ℂ ≅ ℚ̄_l, has height at most c.

## Main definitions and results

* `New.Data.lRatioProd`, `New.Data.HasAbsUpToNormPower`: ratios of Hecke values, and the absolute
  value of a function of the twist up to a constant and a power of the norm of Q.
* `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq`: for a ramified pair with character ν and
  a twist ξ, the character νξ and its inverse are tame, and their products of `L`-values are
  expressed by the ratios of Hecke values.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.CriticalPair`: an integer 1 ≤ z ≤ t and a character ν of weight −c, z ≤ c ≤ 4b, with
  tame part supported on the chosen places.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Modulus _root_.MulChar

variable {P : Parameters} {D : Data P} {c c' : D.MFoldTwist → ℂ}

/-- The residue ring of the modulus ϖ^e·Q attached to ϑ, with (ϖ) the product of the chosen places,
has order (∏ N w)^e · ∏_{w ∈ Q} N w, the first product running over the chosen places w. -/
lemma card_residueRing_twistModulus (e : ℕ) (ϑ : D.TameChar) :
    Fintype.card (D.twistModulus ϑ e).ResidueRing =
      (∏ i : (i : Fin 2) × D.ChosenPlace i, (D.chosenPlace i).q) ^ e * ϑ.normQ := by
  -- the places of `Q` in `D.levelPlaces ϑ` are the elements of `ϑ.Q`
  have h_twist :
      ∏ i : (D.levelPlaces ϑ).TwistIndex, ((D.levelPlaces ϑ).twistPlace i).q = ϑ.normQ :=
    prod_coe_sort ϑ.Q FinPlace.q
  rw [LevelPlaces.card_levelModulus_residueRing, h_twist]
  rfl

section Moduli

variable {f f' : D.MFoldTwist → ℝ}

/-- The character `ν` of a pair and its inverse have the same `L`-function away from the chosen
places and their conjugates. -/
lemma CriticalPair.L_inv (p : D.CriticalPair) :
    p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} =
      p.character.L {w : FinPlace D.E | D.IsChosen w} :=
  p.hasWeight.L_inv p.tamePart_eq_one

/-- For the character `ν` of a critical pair and a tame character `ϑ` of modulus `Q`, the character
`ν ϑ` and its inverse have the same `L`-function away from the chosen places, the places of `Q` and
their conjugates. -/
lemma CriticalPair.L_mul_inv (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) =
      (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) := by
  refine (p.hasWeight.mul ϑ.hasWeight).L_inv fun w hw ↦ ?_
  simp [p.tamePart_eq_one w (fun h ↦ hw (.inl h)), ϑ.tamePart_eq_one w (fun h ↦ hw (.inr h))]

/-- For a pair `p = (ν, z)`, the number `lRatioProd` is the product over `1 ≤ i ≤ z` of the ratios
`CriticalPair.ratio` `= |L(i, (ν ϑ)⁻¹)| / |L(i, ν⁻¹)|` of the pairs `p.lowerPoint i = (ν, i)`; the
sign argument of `CriticalPair.ratio` has its default value `1`. -/
lemma CriticalPair.ofReal_lRatioProd (p : D.CriticalPair) (ϑ : D.TameChar) :
    (D.lRatioProd p.character p.z ϑ : ℂ) = ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ := by
  rw [lRatioProd, Complex.ofReal_prod]
  exact prod_congr rfl fun z hz ↦ by simp [CriticalPair.ratio, CriticalPair.lowerPoint,
    mem_Icc.1 hz]

/-- For a critical pair `p` (a character `ν = p.character` and an integer `z = p.z`) and a tame
character `ϑ` with places `ϑ.Q`, the number `lValueProd` up to `z` for `(ν ϑ)⁻¹` and the chosen
places together with `ϑ.Q` is a product of three factors. They are `lValueProd` for `ν` and the
chosen places, `ϑ.normQ ^ z ^ 2`, and `D.lRatioProd ν z ϑ ^ 2`, the square of the product of ratios
of Hecke L-values. -/
lemma CriticalPair.lValueProd_mul_inv_eq (p : D.CriticalPair) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        D.lRatioProd p.character p.z ϑ ^ 2 := by
  have h_inv : lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z := by simp [lValueProd, p.L_inv]
  have h_eq :
      (lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z : ℂ) =
        (ϑ.normQ : ℂ) ^ p.z ^ 2 *
          (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
            (D.lRatioProd p.character p.z ϑ : ℂ) ^ 2) := by
    simpa [prod_pow, ← p.ofReal_lRatioProd, h_inv] using p.lValueProd_eq_mul_prod_ratio_sq 1 ϑ
  rw [mul_left_comm, ← mul_assoc] at h_eq
  exact_mod_cast h_eq

/-- If `c` has absolute value `f` up to a norm power and `c'` has absolute value `f'` up to a norm
power, then `c * c'` has absolute value `f * f'` up to a norm power. -/
lemma HasAbsUpToNormPower.mul (hcf : D.HasAbsUpToNormPower c f)
    (hcf' : D.HasAbsUpToNormPower c' f') : D.HasAbsUpToNormPower (c * c') (f * f') := by
  obtain ⟨C, k, hc⟩ := hcf
  obtain ⟨C', k', hc'⟩ := hcf'
  refine ⟨C * C', k + k', fun ϑ ↦ ?_⟩
  have h_ne : (ϑ.normQ : ℝ) ≠ 0 := by
    simp [prod_eq_zero_iff]
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul, mul_pow, hc, hc', zpow_add₀ h_ne]
  ring

/-- A function of the twist whose squared norm is a constant times a power of the norm of `𝔪 = ϖᵉ Q`
has absolute value `1` up to a norm power. -/
lemma HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow (e : ℕ) (C : ℝ) (k : ℤ)
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * card (D.twistModulus ϑ e).ResidueRing ^ k) :
    D.HasAbsUpToNormPower c 1 := by
  refine ⟨C * (((∏ i, (D.chosenPlace i).q) ^ e : ℕ) : ℝ) ^ k, k, fun ϑ ↦ ?_⟩
  simp [hc, card_residueRing_twistModulus, mul_zpow, mul_assoc]

lemma HasAbsUpToNormPower.const (a : ℂ) : D.HasAbsUpToNormPower (fun _ : D.MFoldTwist ↦ a) 1 :=
  ⟨‖a‖ ^ 2, 0, by simp⟩

lemma HasAbsUpToNormPower.inv (h : D.HasAbsUpToNormPower c f) : D.HasAbsUpToNormPower c⁻¹ f⁻¹ := by
  obtain ⟨C, k, hc⟩ := h
  exact ⟨C⁻¹, -k, fun ϑ ↦ by simp [hc, zpow_neg, mul_comm, mul_left_comm]⟩

/-- The tame part of `quotientPair n` is nontrivial exactly at the chosen places, since
`1 ≤ n ≤ m`. -/
lemma isRamified_quotientPair (n : D.LiftIndex) : (D.quotientPair n).IsRamified := by
  intro w
  exact D.chiMLocal_zpow_ne_one_iff_isChosen (n.val : ℤ) (by grind [n.2]) (by grind [n.2]) w

end Moduli

/-- Let ν be tame for the squarefree modulus 𝔪₀ = ϖQ with weight γ and character χ of O_E/𝔪₀: ν has
weight γ and a tame part (ψ_w) that is non-trivial exactly at the w ∣ 𝔪₀, and χ = ∏_{w ∣ 𝔪₀} ψ_w.
Then χ is primitive: for each a ≠ 0 in O_E/𝔪₀ some χ(1 + ca) is neither 0 nor 1. -/
lemma isPrimitiveMulChar_of_isTameFor {ϑ : D.TameChar} {ν : AutChar D.E}
    {γ : NumberField.InfinitePlace D.E → ℤ} {χ : MulChar (D.twistModulus ϑ 1).ResidueRing ℂ}
    (h_tame : IsTameFor (D.twistModulus ϑ 1) ν γ χ) : IsPrimitiveMulChar χ := by
  -- Some residue of `a` is nonzero, say at `w`, and `ψ w x ≠ 1` for some unit `x`. Choose `c` so
  -- that `1 + c * a` is `x` at `w` and `1` at the other places.
  intro a ha
  obtain ⟨-, ψ, -, hψ, hχ⟩ := h_tame
  obtain ⟨w, hw, ha'⟩ : ∃ᵉ (w : FinPlace D.E) (hw : w ∈ (D.twistModulus ϑ 1).places),
      modulusResidue (D.twistModulus ϑ 1) hw a ≠ 0 := by
    -- The modulus is a product of distinct primes: Chinese remainder theorem, for `a` as a
    -- `1 × 1` matrix.
    by_contra! h_zero
    simpa [← Matrix.ext_iff, ha, h_zero] using
      matrix_eq_iff_map_modulusResidue_eq (x := !![a]) (y := 0) (D.levelPlaces ϑ).apart.injective
        (D.levelPlaces ϑ).ideal_levelModulus_one
  obtain ⟨x, hx⟩ : ∃ x : (ResField w)ˣ, ψ w x ≠ 1 := ne_one_iff.1 ((hψ w).2 hw)
  obtain ⟨b, hb⟩ : ∃ b : NumberField.RingOfIntegers D.E,
      modulusResidue (D.twistModulus ϑ 1) hw (Ideal.Quotient.mk (D.twistModulus ϑ 1).ideal b) =
        (x - 1) / modulusResidue (D.twistModulus ϑ 1) hw a :=
    algebraMap_ResField_surjective w ((x - 1) / modulusResidue (D.twistModulus ϑ 1) hw a)
  -- `c` is `b` times the idempotent that is `1` at `w` and `0` elsewhere.
  let c : (D.twistModulus ϑ 1).ResidueRing :=
    Modulus.reduction (D.twistModulus ϑ 1) ⟨idem {w}, idem_mem_Ô {w}⟩ *
      Ideal.Quotient.mk (D.twistModulus ϑ 1).ideal b
  have h_self : modulusResidue (D.twistModulus ϑ 1) hw (1 + c * a) = x := by simp [c, hb, ha']
  have h_other (v : (D.twistModulus ϑ 1).places) (hv : v ≠ ⟨w, hw⟩) :
      modulusResidue (D.twistModulus ϑ 1) v.2 (1 + c * a) = 1 := by
    have h_ne : v.1 ≠ w := fun h ↦ hv (Subtype.ext h)
    simp [c, h_ne]
  have h_apply : χ (1 + c * a) = ψ w x := by
    rw [hχ, charOfTamePart_apply, finprod_eq_single _ (Subtype.mk w hw), h_self]
    intro v hv
    simp [h_other v hv]
  exact ⟨c, by simp [h_apply, apply_eq_zero_iff], by rwa [h_apply]⟩

/-- For a ramified critical pair with character `ν` of weight `-negWeight`, a twist `ξ` of modulus
`Q` and `e ≠ 0`, the character `ν ξ` is tame for `𝔪 = ϖᵉ Q` with weight `-negWeight`: its tame part
`ψ = p.tamePart * ξ.tamePart` is non-trivial exactly at the places of `𝔪`, and its character on
`O_E / 𝔪` is `charOfTamePart 𝔪 ψ = ∏_{w ∣ 𝔪} ψ_w`. -/
lemma CriticalPair.isTameFor_mul (p : D.CriticalPair) (hp : p.IsRamified) (ξ : D.Twist) (e : ℕ)
    [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace D.E ↦ -p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart)) := by
  exact isTameFor_of_hasWeight ξ (by simpa using p.hasWeight.mul ξ.hasWeight) hp

/-- For a ramified critical pair with character `ν` of weight `-negWeight`, a twist `ξ` of modulus
`Q` and `e ≠ 0`, the character `(ν ξ)⁻¹` is tame for `𝔪 = ϖᵉ Q` with weight `negWeight`. -/
lemma CriticalPair.isTameFor_mul_inv (p : D.CriticalPair) (hp : p.IsRamified) (ξ : D.Twist) (e : ℕ)
    [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart))⁻¹ := by
  simpa [Pi.neg_def] using (p.isTameFor_mul hp ξ e).inv

/-- For a critical pair `(ν, z)`, a twist `ξ` of modulus `Q`, `e ≠ 0` and a sign, the number
`lValueProd` up to `z` for `(ν ξ) ^ sign` and the places of `𝔪 = ϖᵉ Q` equals the number for `ν` and
the chosen places, times `N(Q) ^ z ^ 2` and the square of the product of the ratios of Hecke
values. -/
lemma CriticalPair.lValueProd_mul_zpow_eq (p : D.CriticalPair) (ξ : D.Twist) (e : ℕ) [NeZero e]
    (sign : ℤˣ) :
    lValueProd (D.twistModulus ξ.toTameChar e).places ((p.character * ξ.toAutChar) ^ sign.val) p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
        (ξ.normQ : ℝ) ^ p.z ^ 2 * D.lRatioProd p.character p.z ξ.toTameChar ^ 2 := by
  rw [places_twistModulus, ← p.lValueProd_mul_inv_eq]
  obtain rfl | rfl := Int.units_eq_one_or sign
  · simp only [Units.val_one, zpow_one, lValueProd, p.L_mul_inv]
  · simp

/-- Let `p = (ν, z)` be a ramified critical pair of `D` of weight `-negWeight`, so the tame part of
`ν` is non-trivial exactly at the chosen places. Let `ξ` be a twist, a tame character whose tame
part is non-trivial at each place of its modulus `Q`. Let `𝔪 = ϖᵉ Q` with `e ≠ 0`, where `ϖ` is the
product of the chosen places. Then `ν ξ` and its inverse are tame for `𝔪`: they have weights
`-negWeight` and `negWeight`, tame part non-trivial exactly at the places of `𝔪`, and character
`charOfTamePart` (or its inverse). For both of them, `lValueProd` equals that for `ν` and the chosen
places, times `ξ.normQ ^ z ^ 2` and the square of `lRatioProd`, the product of the ratios of Hecke
values. -/
theorem CriticalPair.isTameFor_mul_and_lValueProd_eq (p : D.CriticalPair) (hp : p.IsRamified)
    (ξ : D.Twist) (e : ℕ) [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace D.E ↦ -p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart)) ∧
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart))⁻¹ ∧
    ∀ sign : ℤˣ,
      lValueProd (D.twistModulus ξ.toTameChar e).places ((p.character * ξ.toAutChar) ^ sign.val) p.z
        =
        lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
          (ξ.normQ : ℝ) ^ p.z ^ 2 * D.lRatioProd p.character p.z ξ.toTameChar ^ 2 :=
  ⟨p.isTameFor_mul hp ξ e, p.isTameFor_mul_inv hp ξ e, p.lValueProd_mul_zpow_eq ξ e⟩

/-- For a ramified critical pair `(ν, z)`, `1 ≤ n ≤ m` and `e ≠ 0`, the character `(ν ϑⁿ)⁻¹` is tame
for the modulus `twistModulus ϑ e = ϖᵉ Q` ((ϖ) the product of the chosen places, Q the modulus of
ϑ), with weight `negWeight`. -/
lemma CriticalPair.isTameFor_inv_mul_pow (p : D.CriticalPair) (hp : p.IsRamified) (e : ℕ) [NeZero e]
    (n : D.LiftIndex) (ϑ : D.MFoldTwist) :
    IsTameFor (D.twistModulus ϑ e) (p.character * ϑ.toAutChar ^ n.val)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ϑ e) (p.tamePart * ϑ.tamePart ^ n.val))⁻¹ := by
  obtain ⟨-, h_inv, -⟩ := p.isTameFor_mul_and_lValueProd_eq hp (ϑ.powTwist n) e
  exact h_inv

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.SquareLaw
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.extendGL_mul_inclMatrix _root_.GRHReadable.New.inclMatrix_transpose_mul_self _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The finite square law for theta lifts: special data, matched functions and Fourier form

This is linear algebra over a finite ring `R` with a multiplicative character `χ`, behind the
commuting squares of theta lifts. A square law relates a function `L` on `a × n` matrices to a
function `L'` on `n × b` matrices. The rule for a square is the law written out for the weights `p`
and `nextDatum p`, and a second identity follows by applying the rule to a Fourier transform.

## Main definitions and results

* `New.Exchange.SquareLaw`: `L` and `L'` transform by `χ ∘ det`, and `∑ Ψ L' = c ∑ Φ L` for all
  matched functions `Φ`, `Ψ`.
* `New.Exchange.pointDatum`, `New.Exchange.nextDatum`: the point datum, which is the indicator
  function of the matrix `(1; 0)`, and the datum built from a function `p` on `n × a` matrices,
  which has the value `p (-η)`, divided by the number of blocks `s`, at `(η s; 0 1)`.
* `New.Exchange.SquareLaw.sum_eq_nextDatum`: the square law for `p` and `nextDatum p`.
* `New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`: for primitive characters and
  the shapes `n = N`, `a = N ⊕ T`, `b = T`, an identity of the same kind between the Fourier
  transforms of the weights, with a constant of known modulus in place of the group orders.

Notions from other files:
* `New.firstCols e k`, `New.invLastRows e k`: for `k` invertible and indices split by
  `e : b ⊕ a ≃ n`, the columns `b` of `k` and the rows `a` of `k⁻¹`.
* `New.AreMatched ⊤ e χ Φ Ψ`: `Φ` vanishes off the matrices `invLastRows e k`, `Ψ` vanishes off the
  matrices `firstCols e k`, and `Φ (invLastRows e k) = χ (det k) Ψ (firstCols e k)` for all `k`.
* `New.inclMatrix R u`: for a map `u : m → n` of index sets, the `n × m` matrix whose `j`-th column
  is the standard basis vector of index `u j`.
* `New.Exchange.matrixFourier ψ f`: the function `ρ ↦ ∑ v, f v * ψ (tr (ρ v))`.
* `New.Exchange.IsPrimitiveMulChar χ`: for every `a ≠ 0` some `χ (1 + c * a)` is neither `0` nor
  `1`.

## Relation to the literature

See `New.Determinant.Exchange.OneSquare` and `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

section SquareLaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.GRHReadable.Function _root_.Function _root_.MulChar

namespace New.Exchange

variable {R : Type} [Fintype R]
  {a b N n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype N]
  [DecidableEq N] [Fintype n] [DecidableEq n]

/-! ### The square law and the data -/

/-- A sum over matrices with rows `N ⊕ n` is a double sum over the two blocks of rows. -/
lemma sum_eq_sum_fromRows (f : Matrix (N ⊕ n) a R → ℂ) :
    ∑ w : Matrix (N ⊕ n) a R, f w = ∑ y : Matrix N a R, ∑ z : Matrix n a R, f (fromRows y z) := by
  have h_bij : Bijective fun w : Matrix N a R × Matrix n a R ↦ fromRows w.1 w.2 :=
    ⟨fromRows_inj.uncurry, fun w ↦ ⟨(w.toRows₁, w.toRows₂), w.fromRows_toRows⟩⟩
  exact (h_bij.sum_comp f).symm.trans (sum_prod_type _)

/-- A sum over matrices with columns `N ⊕ n` is a double sum over the two blocks of columns. -/
lemma sum_eq_sum_fromCols (f : Matrix a (N ⊕ n) R → ℂ) :
    ∑ w : Matrix a (N ⊕ n) R, f w = ∑ z : Matrix a n R, ∑ y : Matrix a N R, f (fromCols y z) := by
  have h_bij : Bijective fun w : Matrix a N R × Matrix a n R ↦ fromCols w.1 w.2 :=
    ⟨fromCols_inj.uncurry, fun w ↦ ⟨(w.toCols₁, w.toCols₂), w.fromCols_toCols⟩⟩
  exact (h_bij.sum_comp f).symm.trans (sum_prod_type_right _)

/-- A sum over `(N ⊕ n) × (a ⊕ b)` matrices is a fourfold sum over the blocks. -/
lemma sum_eq_sum_fromBlocks (f : Matrix (N ⊕ n) (a ⊕ b) R → ℂ) :
    ∑ w : Matrix (N ⊕ n) (a ⊕ b) R, f w =
      ∑ B : Matrix N b R, ∑ A : Matrix N a R, ∑ D : Matrix n b R, ∑ C : Matrix n a R,
        f (fromBlocks A B C D) := by
  simp only [sum_eq_sum_fromRows f, sum_eq_sum_fromCols, fromRows_fromCols_eq_fromBlocks]

variable [CommRing R]

omit [Fintype R] [Fintype a] [Fintype b] in
/-- The matrix of the inclusion of `a` in `a ⊕ b` is `(1; 0)`. -/
lemma inclMatrix_inl : inclMatrix R Sum.inl = fromRows 1 (0 : Matrix b a R) := by
  ext (i | i) j <;> simp [inclMatrix, Matrix.one_apply]

/-- A sum of `F` weighted by `nextDatum p` is the sum of `F (η s; 0 1)` over all `n × a` matrices
`η` and all `n × b` matrices `s`, weighted by `p (-η)` divided by the number of `n × b` matrices. -/
lemma sum_nextDatum_mul [DecidableEq R] (p : Matrix n a R → ℂ) (F : Matrix (n ⊕ b) (a ⊕ b) R → ℂ) :
    ∑ x : Matrix (n ⊕ b) (a ⊕ b) R, nextDatum p x * F x =
      ∑ s : Matrix n b R, ∑ η : Matrix n a R,
        p (-η) / Fintype.card (Matrix n b R) * F (fromBlocks η s 0 1) := by
  have h_blocks (η : Matrix n a R) (s : Matrix n b R) (C : Matrix b a R) (D : Matrix b b R) :
      nextDatum p (fromBlocks η s C D) =
        if C = 0 then if D = 1 then p (-η) / Fintype.card (Matrix n b R) else 0 else 0 := by
    simp [nextDatum, ite_and, and_comm]
  simp [sum_eq_sum_fromBlocks, h_blocks]

omit [DecidableEq a] in
/-- Complex conjugation commutes with `nextDatum`. -/
lemma star_nextDatum [DecidableEq R] (p : Matrix n a R → ℂ) :
    star (nextDatum (b := b) p) = nextDatum (star p) :=
  funext fun y ↦ by simp [nextDatum, apply_ite star]

/-- If `f g = χ (det g) v` for all invertible `g`, the sum of `χ⁻¹ (det u) f u` over all square
matrices `u` is `v` times the order of the general linear group. -/
lemma sum_inv_det_mul_eq_card_mul [DecidableEq R] (χ : MulChar R ℂ) {f : Matrix a a R → ℂ} {v : ℂ}
    (hf : ∀ g : GL a R, f g.val = χ g.val.det * v) :
    ∑ u : Matrix a a R, χ⁻¹ u.det * f u = Fintype.card (GL a R) * v := by
  have h_ne (g : GL a R) : χ g.val.det ≠ 0 := ((isUnits_det_units g).map χ).ne_zero
  calc _ = ∑ g : GL a R, χ⁻¹ g.val.det * f g.val := by
        refine (sum_of_injective _ Units.val_injective _ _ (fun u hu ↦ ?_) fun _ ↦ rfl).symm
        rw [χ⁻¹.map_nonunit (mt u.isUnit_iff_isUnit_det.2 hu), zero_mul]
    _ = ∑ _g : GL a R, v := by simp only [hf, inv_apply_eq_inv', inv_mul_cancel_left₀ (h_ne _)]
    _ = _ := by simp

/-! ### Consequences of the square law -/

/-- The square law at a point. The hypothesis `hL` says that `L (k x) = χ (det k) L x` and
`L' (y k) = χ (det k) L' y` for invertible `k`, and that `∑ Ψ L' = c ∑ Φ L` for all matched `Φ`,
`Ψ`: they vanish off the rows `a` of `γ⁻¹`, resp. the columns `b` of `γ`, for invertible `γ`, and
there `Φ` is `χ (det γ)` times `Ψ`. Then for an `a × b` matrix `w`, the value of `L'` at `(1; -w)`
times `#GL b R` is `c` times the value of `L` at `(w 1)` times `#GL a R`; the index set `b ⊕ a` of
these two block matrices is identified with `n` by `σ`. -/
lemma SquareLaw.card_mul_apply_fromRows_eq [DecidableEq R] {χ : MulChar R ℂ} {σ : b ⊕ a ≃ n} {c : ℂ}
    {L : Matrix a n R → ℂ} {L' : Matrix n b R → ℂ} (hL : SquareLaw χ σ c L L') (w : Matrix a b R) :
    Fintype.card (GL b R) * L' ((fromRows 1 (-w)).submatrix σ.symm id) =
      c * (Fintype.card (GL a R) * L ((fromCols w 1).submatrix id σ.symm)) := by
  -- Apply the law to the matched functions `χ⁻¹(det x₂) δ(x₂⁻¹ x₁)` and `χ⁻¹(det y₁) δ(-y₂ y₁⁻¹)`,
  -- with `δ` the indicator function of `w`, and evaluate the two sums.
  let δ : Matrix a b R → ℂ := Pi.single w 1
  let rows (y₁ : Matrix b b R) (y₂ : Matrix a b R) : ℂ := L' ((fromRows y₁ y₂).submatrix σ.symm id)
  let cols (x₁ : Matrix a b R) (x₂ : Matrix a a R) : ℂ := L ((fromCols x₁ x₂).submatrix id σ.symm)
  have h_sums : ∑ y₁ : Matrix b b R, χ⁻¹ y₁.det * ∑ y₂, δ (-(y₂ * y₁⁻¹)) * rows y₁ y₂ =
      c * ∑ x₂ : Matrix a a R, χ⁻¹ x₂.det * ∑ x₁, δ (x₂⁻¹ * x₁) * cols x₁ x₂ := by
    have h_law := hL.sum_eq_of_areMatched _ _ (Rows.areMatched_block σ χ δ)
    rw [← (reindex σ (.refl b)).sum_comp, sum_eq_sum_fromRows, ← (reindex (.refl a) σ).sum_comp,
      sum_eq_sum_fromCols] at h_law
    simpa [Rows.blockRowDatum, Rows.blockColDatum, ← mul_sum, mul_assoc] using h_law
  have h_rows (g : GL b R) :
      ∑ y₂, δ (-(y₂ * (g.val)⁻¹)) * rows g.val y₂ = χ g.val.det * rows 1 (-w) :=
    calc _ = L' ((fromRows 1 (-w) * g.val).submatrix σ.symm id) := by
          simp [δ, rows, Pi.single_apply, neg_eq_iff_eq_neg, mul_inv_eq_iff_eq_mul_of_invertible]
      _ = _ := hL.right_mul g _
  have h_cols (g : GL a R) : ∑ x₁, δ ((g.val)⁻¹ * x₁) * cols x₁ g.val = χ g.val.det * cols w 1 :=
    calc _ = L ((g.val * fromCols w 1).submatrix id σ.symm) := by
          simp [δ, cols, Pi.single_apply, inv_mul_eq_iff_eq_mul_of_invertible]
      _ = _ := hL.left_mul g _
  rwa [sum_inv_det_mul_eq_card_mul χ h_rows, sum_inv_det_mul_eq_card_mul χ h_cols] at h_sums

/-- Split `n ⊕ a ⊕ b` into `a` and `n ⊕ b` (`swapFirstTwo`). Let `L`, `L'` satisfy the square law
with constant `c`: they transform by `χ ∘ det` on the left, resp. right, and `∑ Ψ L' = c ∑ Φ L`
whenever `Φ`, `Ψ` vanish off the rows `n ⊕ b` of `γ⁻¹`, resp. the columns `a` of `γ`, for invertible
`γ`, and there `Φ` is `χ (det γ)` times `Ψ`. Evaluate `L'` at `y` stacked on the inclusion matrix
`(1; 0)` of `a` in `a ⊕ b`, and `L` at the inclusion matrix of `n` in `n ⊕ b` placed left of `x`.
Then `#GL a R` times the sum of `L'` weighted by `p y` is `c` times `#GL (n ⊕ b) R` times the sum of
`L` weighted by `nextDatum p x`. -/
lemma SquareLaw.sum_eq_nextDatum [DecidableEq R] {χ : MulChar R ℂ} {c : ℂ}
    {L : Matrix (n ⊕ b) (n ⊕ a ⊕ b) R → ℂ} {L' : Matrix (n ⊕ a ⊕ b) a R → ℂ}
    (hL : SquareLaw χ (swapFirstTwo : a ⊕ n ⊕ b ≃ n ⊕ a ⊕ b) c L L') (p : Matrix n a R → ℂ) :
    Fintype.card (GL a R) * ∑ y : Matrix n a R, p y * L' (fromRows y (inclMatrix R Sum.inl)) =
      c * Fintype.card (GL (n ⊕ b) R) *
        ∑ x : Matrix (n ⊕ b) (a ⊕ b) R, nextDatum p x * L (fromCols (inclMatrix R Sum.inl) x) := by
  -- Take the law at the point `w = (η; 0)`, multiply `(w 1)` on the left by the unipotent matrix
  -- `(1 s; 0 1)`, and sum over `η` with the weights `p (-η)` and average over `s`.
  have h_shear (η : Matrix n a R) (s : Matrix n b R) :
      card (GL a R) * L' (fromRows (-η) (inclMatrix R .inl)) =
        c * (card (GL (n ⊕ b) R) * L (fromCols (inclMatrix R .inl) (fromBlocks η s 0 1))) := by
    let w : Matrix (n ⊕ b) a R := fromRows η 0
    let u : GL (n ⊕ b) R := .mk'' (fromBlocks 1 s 0 1) (by simp)
    have h_rows : fromRows (-η) (inclMatrix R .inl) =
        (fromRows 1 (-w)).submatrix (swapFirstTwo (b := b)).symm id := by
      simp [← ext_iff, w, swapFirstTwo, inclMatrix, Matrix.one_apply]
    have h_cols : fromCols (inclMatrix R .inl) (fromBlocks η s 0 1) =
        u.val * (fromCols w 1).submatrix id swapFirstTwo.symm := by
      simp [← ext_iff, u, w, swapFirstTwo, inclMatrix, Matrix.mul_apply, Matrix.one_apply]
    have h_det : u.val.det = 1 := by simp [u]
    rw [h_rows, h_cols, hL.left_mul u, h_det, map_one, one_mul, hL.card_mul_apply_fromRows_eq w]
  rw [← neg_bijective.sum_comp, sum_nextDatum_mul, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun η _ ↦ ?_
  calc _ = ∑ _s : Matrix n b R, p (-η) / card (Matrix n b R) *
          (card (GL a R) * L' (fromRows (-η) (inclMatrix R .inl))) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field [Fintype.card_ne_zero]
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun s _ ↦ by
          linear_combination p (-η) / card (Matrix n b R) * h_shear η s

/-! ### The matched function of a function, and blocks of invertible matrices -/

end New.Exchange

end SquareLaw

/-!
## The square law after Fourier transform

`New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum` is the second of two identities
over a finite ring `R` deduced from the square law `New.Exchange.SquareLaw`. It is the first,
`New.Exchange.SquareLaw.sum_eq_nextDatum`, applied to a Fourier transform
(`New.Exchange.matrixFourier`); the Gauss sum of `χ ∘ det`
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`) gives the constant, through
`New.Exchange.exists_sum_matrixFourier_nextDatum_eq`.
-/

section SquareLawFourier

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New.Exchange

/-- Let `ψ` be a primitive additive character. For a function `p` on `n × a` matrices, `nextDatum p`
is the function on `(n ⊕ b) × (a ⊕ b)` matrices that takes at each `(η s; 0 1)`, with `η` of size
`n × a` and `s` any `n × b` matrix, the value `p (-η)` divided by the number of `n × b` matrices,
and is `0` elsewhere. Its Fourier transform `ρ ↦ ∑ v, nextDatum p v * ψ (tr (ρ v))` takes at a block
matrix `(A B; C D)` the value of the transform of `p` at `-A` times `ψ (tr D)` if `C = 0`, and the
value `0` otherwise. -/
lemma matrixFourier_nextDatum_fromBlocks {R a b n : Type} [CommRing R] [Fintype R] [DecidableEq R]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (p : Matrix n a R → ℂ) (A : Matrix a n R)
    (B : Matrix a b R) (C : Matrix b n R) (D : Matrix b b R) :
    matrixFourier ψ (nextDatum p) (fromBlocks A B C D) =
      if C = 0 then matrixFourier ψ p (-A) * ψ D.trace else 0 := by
  have h_trace (η : Matrix n a R) (s : Matrix n b R) :
      (fromBlocks A B C D * fromBlocks η s (0 : Matrix b a R) (1 : Matrix b b R)).trace =
        (A * η).trace + (C * s).trace + D.trace := by
    simp [fromBlocks_multiply, trace, sum_add_distrib, add_assoc]
  have h_neg : ∑ η : Matrix n a R, p (-η) * ψ (A * η).trace = matrixFourier ψ p (-A) :=
    sum_bijective _ neg_bijective _ _ fun η ↦ by simp
  calc _ = ∑ s : Matrix n b R, ∑ η : Matrix n a R, p (-η) / card (Matrix n b R) *
          (ψ (A * η).trace * ψ (C * s).trace * ψ D.trace) := by
        simp only [matrixFourier, sum_nextDatum_mul, h_trace, ψ.map_add_eq_mul]
    _ = (∑ η : Matrix n a R, p (-η) * ψ (A * η).trace) * ψ D.trace *
          ((∑ s : Matrix n b R, ψ (C * s).trace) / card (Matrix n b R)) := by
        simp only [sum_div, mul_sum, sum_mul]
        exact sum_congr rfl fun s _ ↦ sum_congr rfl fun η _ ↦ by ring
    _ = _ := by simp [h_neg, sum_addChar_trace_mul hψ, ite_div]

/-- Let the additive character `ψ` and the multiplicative character `χ` of the finite ring `R` be
primitive. There is `γ`, with `‖γ‖² = #R ^ (#T (#T + 2 #N))`, such that the following holds for all
`p` and all `L` that transform by `χ ∘ det` on the left. Let `ι = inclMatrix R Sum.inl`, the
`(N ⊕ T) × N` matrix `(1; 0)` with the identity in the rows `N`, and evaluate `L` at `(ι x)`. The
sum weighted by the Fourier transform of the conjugate of `nextDatum p` is `γ` times the sum
weighted by `nextDatum` of the Fourier transform of the conjugate of `p`. -/
lemma exists_sum_matrixFourier_nextDatum_eq {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (N M T : Type) [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype T]
    [DecidableEq T] {χ : MulChar R ℂ} {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (hχ : IsPrimitiveMulChar χ) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = card R ^ (card T * (card T + card N * 2)) ∧
      ∀ {L : Matrix (N ⊕ T) (N ⊕ M ⊕ T) R → ℂ} (p : Matrix M N R → ℂ),
        (∀ (k : GL (N ⊕ T) R) (x : Matrix (N ⊕ T) (N ⊕ M ⊕ T) R),
          L (k.val * x) = χ k.val.det * L x) →
        ∑ x : Matrix (N ⊕ T) (M ⊕ T) R,
            matrixFourier ψ (star (nextDatum p)) x * L (fromCols (inclMatrix R Sum.inl) x) =
          γ * ∑ x : Matrix (N ⊕ T) (M ⊕ T) R,
            nextDatum (matrixFourier ψ (star p)) x * L (fromCols (inclMatrix R Sum.inl) x) := by
  -- The first weight spreads over all corner blocks `d` with the factor `ψ (tr d)`, the second
  -- lives on `d = 1`. So `γ` is the Gauss sum `G` of `χ ∘ det` times the number of blocks `s`.
  obtain ⟨G, h_norm, h_fourier⟩ : ∃ G : ℂ, ‖G‖ ^ 2 = (card R : ℝ) ^ card T ^ 2 ∧
      ∀ S : Matrix T T R → ℂ,
        (∀ (g : GL T R) (d : Matrix T T R), S (g.val * d) = χ g.val.det * S d) →
        ∀ y : Matrix T T R, matrixFourier ψ S y = G * χ⁻¹ y.det * S 1 :=
    exists_matrixFourier_eq_mul_inv_det hψ hχ
  refine ⟨G * card (Matrix N T R), ?_, fun {L} p h_left ↦ ?_⟩
  · have h_card : card (Matrix N T R) = card R ^ (card T * card N) := by
      simp [card_congr of.symm, pow_mul]
    rw [norm_mul, mul_pow, h_norm, h_card, Complex.norm_natCast, Nat.cast_pow]
    ring
  set q : Matrix N M R → ℂ := matrixFourier ψ (star p) with hq
  let K (η : Matrix N M R) (s : Matrix N T R) (d : Matrix T T R) : ℂ :=
    L (fromCols (inclMatrix R .inl) (fromBlocks η s 0 d))
  -- Replacing the corner block `d` by `g d` multiplies `K η s d` by `χ (det g)`, so the Fourier
  -- transform of `K η s`, taken at `1`, is `G` times the value at `d = 1`.
  have h_corner (η : Matrix N M R) (s : Matrix N T R) : ∑ d, K η s d * ψ d.trace = G * K η s 1 := by
    have hK (g : GL T R) (d : Matrix T T R) : K η s (g.val * d) = χ g.val.det * K η s d := by
      let u : GL (N ⊕ T) R := blockGL (1, g)
      have h_mul : fromCols (inclMatrix R .inl) (fromBlocks η s 0 (g.val * d)) =
          u.val * fromCols (inclMatrix R .inl) (fromBlocks η s 0 d) := by
        simp [u, inclMatrix_inl, fromBlocks_mul_fromRows, fromBlocks_multiply]
      have h_det : u.val.det = g.val.det := by simp [u]
      simp only [K, h_mul, h_left u, h_det]
    simpa [matrixFourier] using h_fourier (K η s) hK 1
  calc _ = ∑ s : Matrix N T R, ∑ η : Matrix N M R, q (-η) * ∑ d, K η s d * ψ d.trace := by
        rw [star_nextDatum, sum_eq_sum_fromBlocks]
        simp [matrixFourier_nextDatum_fromBlocks hψ, ← hq, K, mul_sum, mul_assoc, mul_comm (L _)]
    _ = G * card (Matrix N T R) * ∑ s, ∑ η, q (-η) / card (Matrix N T R) * K η s 1 := by
        simp only [h_corner, mul_sum]
        exact sum_congr rfl fun s _ ↦ sum_congr rfl fun η _ ↦ by field [Fintype.card_ne_zero]
    _ = _ := by rw [sum_nextDatum_mul]

/-- Let the additive character `ψ` and the multiplicative character `χ` of the finite ring `R` be
primitive. There is `γ`, with `‖γ‖⁻² = #R ^ (#T (#T + 2 #N))`, such that the following holds for all
`p`, `c`, `L` and `L'`. Split `N ⊕ (N ⊕ T) ⊕ T` into the middle block and the two outer blocks
(`swapFirstTwo`), and assume the square law: `L`, `L'` transform by `χ ∘ det` on the left, resp.
right, and `∑ Ψ L' = c ∑ Φ L` whenever `Φ`, `Ψ` vanish off the outer rows of `k⁻¹`, resp. the middle
columns of `k`, for invertible `k`, and there `Φ` is `χ (det k)` times `Ψ`. Evaluate `L'` at `y`
stacked on the matrix `(1; 0)` of the inclusion of `N ⊕ T` in `(N ⊕ T) ⊕ T`, and `L` at that of the
inclusion of `N` in `N ⊕ T` placed left of `x`. The sum of `L'` weighted by the Fourier transform of
the conjugate of `p` is `γ c` times the sum of `L` weighted by the transform of the conjugate of
`nextDatum p`. -/
lemma SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum {R : Type} [CommRing R] [Fintype R]
    [DecidableEq R]
    (N T : Type) [Fintype N] [DecidableEq N] [Fintype T] [DecidableEq T] {χ : MulChar R ℂ}
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (hχ : IsPrimitiveMulChar χ) :
    ∃ γ : ℂ,
      -- (a) the modulus of the constant
      ‖γ‖ ^ 2 * card R ^ (card T * (card T + card N * 2)) = 1 ∧
      -- (b) the identity between the two sums
      ∀ {c : ℂ} {L : Matrix (N ⊕ T) (N ⊕ (N ⊕ T) ⊕ T) R → ℂ}
        {L' : Matrix (N ⊕ (N ⊕ T) ⊕ T) (N ⊕ T) R → ℂ} (p : Matrix (N ⊕ T) N R → ℂ),
        SquareLaw χ (swapFirstTwo (a := N ⊕ T) (b := T) (n := N)) c L L' →
        ∑ y : Matrix N (N ⊕ T) R,
            matrixFourier ψ (star p) y * L' (fromRows y (inclMatrix R Sum.inl)) =
          γ * c * ∑ x : Matrix (N ⊕ T) ((N ⊕ T) ⊕ T) R,
            matrixFourier ψ (star (nextDatum p)) x * L (fromCols (inclMatrix R Sum.inl) x) := by
  -- Apply `SquareLaw.sum_eq_nextDatum` to the Fourier transform `q` of `star p`, and pass from
  -- `nextDatum q` to the transform of `star (nextDatum p)`.
  obtain ⟨γ, h_norm, h_transform⟩ := exists_sum_matrixFourier_nextDatum_eq N (N ⊕ T) T hψ hχ
  have h_pos : 0 < ‖γ‖ ^ 2 := lt_of_lt_of_eq (by positivity) h_norm.symm
  have hγ : γ ≠ 0 := by simpa using h_pos.ne'
  refine ⟨γ⁻¹, by simp [← h_norm, hγ], fun {c L L'} p hL ↦ ?_⟩
  let q : Matrix N (N ⊕ T) R → ℂ := matrixFourier ψ (star p)
  -- The two general linear groups in the rule have the same order.
  have h_rule : ∑ y : Matrix N (N ⊕ T) R, q y * L' (fromRows y (inclMatrix R Sum.inl)) =
      c * ∑ x, nextDatum q x * L (fromCols (inclMatrix R Sum.inl) x) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (by linear_combination hL.sum_eq_nextDatum q)
  rw [h_rule, h_transform p hL.left_mul]
  field

end New.Exchange

end SquareLawFourier

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.TriangleLifts
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts as a triangle of arrows: spaces, lifts, descents and the first lift

This file arranges the theta lifts between the hermitian spaces `D.gridSpace i z 0 n` in a triangle
of positions `(i, n)`. The flag `z` selects one of two chains of spaces; see
`New.Determinant.Chain.ChainNorms`. The lift and the transposed lift of forms along an edge
(`New.Exchange.IsEdgeFamily`) with a finite datum modulo a modulus are `New.Exchange.modLift` and
`New.Exchange.modTransposedLift`, and this file writes them as integrals and treats the opposite
space. It defines the spaces and lifts of the triangle, and it proves, for `i < m`, the injectivity
and the norm of the first lift of row `i` on the subspace of fixed level. It also defines the left
and reversed pairs, the descents `New.Data.triangleTransposedLift` from `(i, n + 1)` to `(i + 1, n)`
along a left pair, and the ascents `New.Data.triangleReversedLift` from `(i + 1, n)` to `(i, n + 1)`
along the reversed pair.

## Main definitions and results

* `New.Data.TriangleForm`, `New.Data.triangleLift`, `New.Data.triangleNegEquiv`,
  `New.Data.triangleBase`, `New.Data.triangleEmbedding`: the forms at `(i, n)`, the lift to
  `(i, n + 1)`, the copies at `(i, 0)` of the forms at `(0, 0)`, the subspace of fixed level, and
  its embedding at `(i, 0)`.
* `New.Data.triangleFirstLift`, `New.Data.exists_hasSum_inner_triangleFirstLift`: the first lift of
  a row, read on forms at `(0, 0)`; for `i < m`, its injectivity and norm on the subspace of fixed
  level, by Rallis' formula `New.SiegelWeil.rallis_inner_product_cosetTerm`.

Notions from other files:
* `New.Data.gridSpace`: The hermitian space at the node (i, j) of grid z with offset o, for the
  signs `New.Data.gridSigns`.
* `New.Data.chosenLevel`: The level J_M consists of the elements of K₀ = `New.stdLevel` that are 1
  modulo the chosen places `New.Data.chosenPlace`.
* `New.Data.triangleModulus`, `New.Data.triangleGLCard`: the modulus 𝔪 of the triangle, and the
  order of the general linear group of a node modulo 𝔪. A lift times this order is the lift for the
  measure that gives the principal level of 𝔪 the volume 1.

## Relation to the literature

See `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

section TriangleArrows

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.Fintype _root_.LinearMap

namespace New

open _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Modulus _root_.GRHReadable.New.SiegelWeil _root_.ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

/-! ### The opposite space; lifts and transposed lifts as integrals -/

/-- The transposed lift `modTransposedLift S T α Φ Ψ e' e y` is linear in `Ψ`: it is the sum over
matrices `x` of `Ψ x` times the transposed lift for the indicator function `Pi.single x 1` of
`x`. -/
lemma Exchange.modTransposedLift_eq_sum (α : ∀ (M : Type) [Fintype M], AutChar E) {𝔪 : Modulus E}
    (Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ) (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) (y : T.Form e') :
    modTransposedLift S T α Φ Ψ e' e y =
      ∑ x : Matrix N' N 𝔪.ResidueRing, Ψ x • modTransposedLift S T α Φ (Pi.single x 1) e' e y := by
  rw [modTransposedLift, modDatum_eq_sum]
  simp

/-- The theta lift of a function `y`, with finite datum `Ψ` modulo `𝔪` and polynomial `Φ` at
infinity, is the integral of `y` against the theta kernel `modKernel`. -/
lemma Exchange.lift_modDatum_apply (α β : AutChar E) {𝔪 : Modulus E}
    (Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ) (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (y : G E s → ℂ) (h : G E s') :
    Space.lift (pairThetaKer S T α β)
        (modDatum S T 𝔪 Ψ (Fock.polyVector (realSigns E (homSigns s s')) Φ)) y h =
      ∫ g : G E s, modKernel S T α β 𝔪 Ψ Φ g h * y g ∂S.quotMeasure :=
  rfl

/-- Let `Φ` make an edge (`IsEdgeFamily`) with types `k` on `S`, `k'` on `T` and flag `d`. The
transposed lift to `S` of a form `x` on `T` of the conjugate type `k' !d` is the integral of `x`
over the quotient of `T` against the theta kernel `modKernel`. -/
lemma Exchange.IsEdgeFamily.modTransposedLift_apply {α : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ} (h_edge : IsEdgeFamily α k k' d Φ)
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) (x : T.Form (k' !d)) (g : G E s) :
    (modTransposedLift S T (α j) Φ Ψ (k' !d) (k !d) x).val g =
      ∫ h : G E s', modKernel S T (α j N) (α j N') 𝔪 Ψ Φ g h * x.val h ∂T.quotMeasure :=
  congrFun ((h_edge.isArrow_swap S T Ψ j).coe_formLift x) g

/-- Let the polynomial `Φ` make an edge (`IsEdgeFamily`) for the characters `α j`, `j : I`, and the
pairs `k`, `k'` of conjugate cuspidal types: its Fock vector matches the types `k d` and `k' d` in
the real Weil representation. Fix `j`, a function `Ψ` on matrices modulo `𝔪`, a finite adelic point
`u` of the group of `T` and a form `x` on `T` of type `k' !d`. The transposed lift to `S` of the
right translate (`formRep`) of `x` by `u⁻¹` is the integral of `x` over the automorphic quotient of
`T` against the right translate by `u` of `modKernel`, the theta kernel with characters `α j N`,
`α j N'` of the Schwartz function that is `Φ` at infinity, `Ψ` at `𝔪` and the vacuum elsewhere. -/
lemma Exchange.IsEdgeFamily.modTransposedLift_formRep_inv_apply
    {α : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ} (h_edge : IsEdgeFamily α k k' d Φ)
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) (u : Gf E N') (x : T.Form (k' !d))
    (g : G E s) :
    (modTransposedLift S T (α j) Φ Ψ (k' !d) (k !d) (T.formRep (k' !d) u⁻¹ x)).val g =
      ∫ h : G E s', modKernel S T (α j N) (α j N') 𝔪 Ψ Φ g (h * (1, u)) * x.val h
        ∂T.quotMeasure := by
  rw [(h_edge.isArrow_swap S T Ψ j).coe_formLift,
    show (T.formRep (k' !d) u⁻¹ x).val = fun h ↦ x.val (h * (1, u)⁻¹) from
      funext fun h ↦ by simp [formRep_apply],
    ← ThetaKernel.lift_omega_left _ x.prop.toIsAutomorphic (1, u)]
  simp [Space.lift, modKernel, pairTheta, rep_apply_apply]

/-- The pair of central elements `𝔪.flipScalar` of the unitary groups of `S` and `T` acts on a datum
`φ`, in the Weil representation `pairWeil`, by the value of the character `pairChar`. -/
lemma pairWeil_flipScalar (α β : AutChar E) (𝔪 : Modulus E) (φ : 𝒮 (S.hom T)) :
    pairWeil S T α β ((1, 𝔪.flipScalar N), 1, 𝔪.flipScalar N') φ =
      pairChar (s := s) (s' := s') α β ((1, 𝔪.flipScalar N), 1, 𝔪.flipScalar N') • φ := by
  rw [pairWeil_apply, Modulus.flipScalar, Modulus.flipScalar, G.onHom_scalarFin]
  simp [Prod.mk_one_one]

namespace Data

-- The index type of the node `(i, n + 1)` unfolds to a sum type, and `kernelPair l s false` to
-- `typeKernel l s`; rewriting below has to see through both.
attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

omit [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
/-- Every polynomial `P` is the signed transpose `flipPoly s t` of the polynomial obtained from some
`Q` by conjugating the coefficients. -/
lemma exists_flipPoly_map_conj_eq (s : N → ℤˣ) (t : N' → ℤˣ)
    (P : MvPolynomial (NumberField.InfinitePlace E × N × N') ℂ) :
    ∃ Q : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ,
      flipPoly s t (MvPolynomial.map conj Q) = P := by
  -- The same map with the two sign vectors exchanged undoes it, because the signs square to `1`.
  refine ⟨flipPoly t s (P.map conj), ?_⟩
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    have h_var : flipPoly s t (.map conj (flipPoly t s (.map conj (.X v)))) = .X v := by
      -- `zsmul_eq_mul` is excluded so that the two signs meet in one scalar
      simp [flipPoly, Int.cast_smul_eq_zsmul, pairSign, -zsmul_eq_mul, smul_smul, ← Units.val_mul,
        mul_comm (t _)]
    simp only [map_mul, hp, h_var]

/-! ### Left and reversed pairs, descents and ascents -/

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

lemma triangleLift_eq_triangleDatumLift :
    D.triangleLift z ϑ i n = D.triangleDatumLift z ϑ i n
      (pointDatum (triangleModulus z ϑ).ResidueRing) :=
  rfl

variable {i n}

/-- The reversed lift `triangleReversedLift` with finite datum `Ψ` equals the sum, over matrices `η`
modulo `triangleModulus z ϑ`, of `Ψ η` times the lift with the datum `Pi.single η 1`. -/
lemma triangleReversedLift_eq_sum (Φ : D.EdgePoly z (n + 1) n) (Ψ : D.EdgeDatum z ϑ (n + 1) n)
    (y : D.TriangleForm z (i + 1) n) :
    D.triangleReversedLift z ϑ i n Φ Ψ y =
      ∑ η : Matrix (D.GridIndex z 0 n) (D.GridIndex z 0 (n + 1)) (triangleModulus z ϑ).ResidueRing,
        Ψ η • D.triangleReversedLift z ϑ i n Φ (Pi.single η 1) y := by
  apply modTransposedLift_eq_sum

/-- For `i + n < D.m`, the kernels, characters and polynomial of the lift from the node `(i, n)` to
the node `(i, n + 1)` form an edge (`IsEdgeFamily`). -/
lemma isEdgeFamily_triangleKernel (h_lt : i + n < D.m) :
    IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.gridChar ϑ (!z) (n + i)) (D.triangleKernel z i n)
      (D.triangleKernel z i (n + 1)) false (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)) :=
  isEdgeFamily_of_paramsCorrespond _ false (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (n + i) _)
    (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (n + i) _)
    (D.paramsCorrespond_grid_succ_right z i 0 n D.m.zero_le (by omega) (.inr rfl))

lemma exists_isReversedPair (h_lt : i + n < D.m) :
    ∃ Φ : D.EdgePoly z (n + 1) n, D.IsReversedPair z i n Φ := by
  refine ⟨_, isEdgeFamily_of_paramsCorrespond _ true (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) ?_⟩
  rw [zero_add]
  exact (D.paramsCorrespond_leftPair z h_lt).2

end Data

end New

end TriangleArrows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.ChainNorms
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Norms along the chain of theta lifts and injectivity of ι_ϑ

This file proves the two commutation relations in the squares of the triangle of lifts and
computes the adjoints of descents. With these, the lifts satisfy the conditions
`New.Exchange.IsTriangle`. This file then compares the chain ι_ϑ (`New.Data.lowerChainAtLevel`)
with the weighted chain of the triangle `z = false`. Here J_M is the principal level at the chosen
places `New.Data.chosenPlace`, and Q is the product of the places of the twist ϑ. The weighted
chain `New.Exchange.weightedChain` is the composite of the lifts `New.Data.triangleLift`, the n-th
multiplied by N_n = `New.Data.triangleGLCard` false ϑ n, an order of GL over a residue ring.

The node `(i, n)` of a triangle is the space of the interval `[i + 1, i + n]`: it has the stem and
the blocks `i + 1, …, i + n`. The nodes `(i, 0)` are the empty intervals; they carry the space at
`(0, 0)` negated `i` times. The lift `triangleLift` goes along a right pair and adds the last block.
The descent `triangleTransposedLift` is a transposed lift along a left pair and removes the first
block; it stands for the adjoint of the map that adds this block. The ascent `triangleReversedLift`
is a transposed lift along the reversed pair and adds the first block. The flag `z = false` selects
the chain Y₀, …, Y_m, and `z = true` the second chain, which is untwisted, has blocks of length
`t - 1` and starts from Y₀ plus a line.

## Main definitions and results

* `New.Data.exists_triangleLift_triangleTransposedLift_comm`,
  `New.Data.exists_triangleTransposedLift_adjoint_comm`: the two commutation relations, with the
  moduli of their constants.
* `New.Data.exists_isTriangle`: with suitable descents these data satisfy the conditions
  `New.Exchange.IsTriangle`; for `z = false` also `New.Exchange.HasSquareModuli`, with the ratios of
  Hecke values `New.Data.quotientRatio` as moduli.
* `New.Data.inner_lowerChainAtLevel`: inner products of lifts are a multiple of those along the
  chain.
* `New.Data.lowerChainAtLevel_injective`: ι_ϑ is injective, because the chain is.

Notions from other files:
* `New.Data.RowIndex`, `New.Data.Y`: The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, a
  middle vector, and e*₁, …, e*_ϱ. The basis index set of Y_j: the block `RowIndex`, then j blocks
  of t indices each.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `New.Data.chosenLevel`, `New.Data.lastLevel`: The level J_M consists of the elements of
  K₀ = `New.stdLevel` that are 1 modulo the chosen places `New.Data.chosenPlace`. The level J_ϑ(Y_m)
  on Y_m consists of those elements of J_M that are block upper triangular modulo Q.
* `New.Data.triangleModulus`, `New.Data.triangleGLCard`: the modulus 𝔪 of the triangle, and the
  order of the general linear group of a node modulo 𝔪. A lift times this order is the lift for the
  measure that gives the principal level of 𝔪 the volume 1.
* `New.Data.HasAbsUpToNormPower c f`: `‖c ϑ‖²` is `(f ϑ)²` times a constant, possibly zero, and a
  fixed integral power of the norm of Q.

## Relation to the literature

The chain of m theta lifts from U(Y_0) to the definite U(Y_m), mostly outside the range of Rallis's
formula, is injective at level J_M. On target forms its Gram form is that of a product of m Hecke
operators times a scalar whose modulus is a product of ratios of Hecke values. The norm and
injectivity of a single cuspidal theta lift, also below Weil's range, are known in the literature.
Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil formula and Rallis inner product formula (Thm
1.3), 2014; Bruinier–Funke, Injectivity of the Kudla–Millson lift, 2010; He, Compositions of theta
correspondences, 2005.
-/

noncomputable section

section TriangleArrows

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.Fintype _root_.LinearMap

namespace New

open _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Modulus _root_.GRHReadable.New.SiegelWeil _root_.ComplexInnerProductSpace

namespace Data

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

/-! ### The two squares -/

/-- If `‖c ϑ‖ ^ 2` is the inverse of a fixed power of the number of elements of the residue ring of
`triangleModulus false ϑ`, then `c` has modulus `1` in the sense of `HasAbsUpToNormPower`. -/
lemma HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one {P : Parameters} {D : Data P}
    {c : D.MFoldTwist → ℂ} {k : ℕ}
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 * card (triangleModulus false ϑ).ResidueRing ^ k = 1) :
    D.HasAbsUpToNormPower c 1 := by
  refine .of_norm_sq_eq_mul_card_zpow 1 1 (-k) fun ϑ ↦ ?_
  rw [one_mul, _root_.zpow_neg, _root_.zpow_natCast]
  exact eq_inv_of_mul_eq_one_left (hc ϑ)

/-- The commutation relation in the square with reversed pairs of the triangle `z = false` (the
twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The reversed lifts
`triangleReversedLift` go from `(i + 1, j)` to `(i, j + 1)`. They are formed with polynomials `Φ₀`,
`Φ₁` that make edges along the reversed pairs at `(i, n)`, `(i, n + 1)` (`IsReversedPair`), and with
`fourierDatum`, the Fourier transform of the complex conjugate, of a datum `Ψ` and of its extension
`nextDatum Ψ` to the next column. The reversed lift followed by the lift is `γ ϑ` times the lift
followed by the reversed lift, where `‖γ ϑ‖²` is a constant times a fixed power of the norm of the
modulus Q of the twist `ϑ` (`HasAbsUpToNormPower γ 1`). -/
theorem exists_triangleLift_triangleReversedLift_comm {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly false (n + 1) n}
    {Φ₁ : D.EdgePoly false (n + 1 + 1) (n + 1)} (h_rev₀ : D.IsReversedPair false i n Φ₀)
    (h_rev₁ : D.IsReversedPair false i (n + 1) Φ₁) :
    ∃ γ : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower γ 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (y : D.TriangleForm false (i + 1) n)
          (x : D.TriangleForm false i (n + 1 + 1)),
        ⟪x, D.triangleLift false ϑ i (n + 1)
          (D.triangleReversedLift false ϑ i n Φ₀ (D.fourierDatum false ϑ Ψ) y)⟫ =
          γ ϑ * ⟪x, D.triangleReversedLift false ϑ i (n + 1) Φ₁
            (D.fourierDatum false ϑ (nextDatum Ψ))
            (D.triangleLift false ϑ (i + 1) n y)⟫ := by
  -- The modulus is squarefree, so the tame character `χ ϑ` is primitive. Expand both Fourier
  -- transforms in point data and apply `SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`.
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  let ν : D.CriticalPair := D.quotientPair dist
  let χ (ϑ : D.MFoldTwist) : MulChar (triangleModulus false ϑ).ResidueRing ℂ :=
    ((triangleModulus false ϑ).charOfTamePart (ν.tamePart * ϑ.tamePart ^ (n + 1)))⁻¹
  have h_tame (ϑ : D.MFoldTwist) : IsTameFor (triangleModulus false ϑ)
      (ν.character * ϑ.toAutChar ^ (n + 1))⁻¹ (fun τ ↦ ν.negWeight τ) (χ ϑ) :=
    ν.isTameFor_inv_mul_pow (isRamified_quotientPair dist) 1 dist ϑ
  choose C κ c _hc_ne hc_norm h_law using
    D.exists_squareLaw_triangleReversedLift h_lt dist.prop h_rev₀ h_rev₁ h_tame
  choose γ hγ h_fourier using fun ϑ : D.MFoldTwist ↦
    SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum (D.Y n) (Fin D.t)
      (isPrimitive_primAddChar _)
      (isPrimitiveMulChar_of_isTameFor (h_tame ϑ))
  refine ⟨γ * fun ϑ ↦ κ / c ϑ, ?_, fun ϑ Ψ y x ↦ ?_⟩
  · have h_gauss : D.HasAbsUpToNormPower γ 1 := .of_norm_sq_mul_card_pow_eq_one hγ
    have h_exchange : D.HasAbsUpToNormPower (fun ϑ ↦ κ / c ϑ) 1 :=
      .of_norm_sq_eq_mul_card_zpow 1 (‖κ‖ ^ 2 / C) 0 (by simp [hc_norm, div_pow])
    simpa using h_gauss.mul h_exchange
  · let R : Type := (triangleModulus false ϑ).ResidueRing
    have h_points :
        ∑ η : Matrix (D.GridIndex false 0 n) (D.GridIndex false 0 (n + 1)) R,
            D.fourierDatum false ϑ Ψ η *
              ⟪x, D.triangleLift false ϑ i (n + 1)
                (D.triangleReversedLift false ϑ i n Φ₀ (Pi.single η 1) y)⟫ =
          γ ϑ * (κ / c ϑ) *
            ∑ ξ : Matrix (D.GridIndex false 0 (n + 1)) (D.GridIndex false 0 (n + 1 + 1)) R,
              D.fourierDatum false ϑ (n := n + 1) (n' := n + 1 + 1) (nextDatum Ψ) ξ *
                ⟪x, D.triangleReversedLift false ϑ i (n + 1) Φ₁ (Pi.single ξ 1)
                  (D.triangleLift false ϑ (i + 1) n y)⟫ := by
      -- the index types of the nodes unfold to the sum types of
      -- `exists_sum_matrixFourier_eq_sum_nextDatum`
      simpa [triangleLift_eq_triangleDatumLift] using! h_fourier ϑ Ψ (h_law ϑ y (innerₛₗ ℂ x))
    rw [D.triangleReversedLift_eq_sum false ϑ Φ₀, D.triangleReversedLift_eq_sum false ϑ Φ₁]
    simpa [inner_sum, inner_smul_right] using h_points

/-! ### Adjoints of descents and the triangle conditions -/

/-- Reversal of the theta kernel of a left pair of the triangle `z = false` (the twisted one),
between the hermitian spaces `V`, `W` at the nodes `(i + 1, n)`, `(i, n + 1)`, with the characters
`χ ϑ n`, `χ ϑ (n + 1)` given by `leftPairChar`. The kernel `modKernel` depends on a datum `Ψ`, a
function on matrices modulo the modulus (`EdgeDatum`), and a polynomial `Φ` at infinity
(`EdgePoly`). Its conjugate is `τ ϑ ≠ 0` times the kernel from `W` to `V` with datum
`fourierDatum Ψ`, the Fourier transform of the conjugate of `Ψ`, and with the signed transpose
`flipPoly` of the conjugate of `Φ`, translated by the scalar matrix `reversalScalar`. Here `‖τ ϑ‖²`
is a constant times a fixed power of the norm of the modulus Q of `ϑ`. -/
lemma exists_conj_modKernel_leftPair_eq {P : Parameters} (D : Data P) (i n : ℕ) :
    let V : Space D.E (D.GridIndex false 0 n) (D.gridSigns false (i + 1) 0 n) :=
      D.gridSpace (i + 1) false 0 n
    let W : Space D.E (D.GridIndex false 0 (n + 1)) (D.gridSigns false i 0 (n + 1)) :=
      D.gridSpace i false 0 (n + 1)
    let χ (ϑ : D.MFoldTwist) (j : ℕ) : AutChar D.E :=
      D.leftPairChar false ϑ i (D.GridIndex false 0 j)
    ∃ τ : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower τ 1 ∧ (∀ ϑ : D.MFoldTwist, τ ϑ ≠ 0) ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (Φ : D.EdgePoly false n (n + 1))
          (g : New.G D.E (D.gridSigns false (i + 1) 0 n))
          (h : New.G D.E (D.gridSigns false i 0 (n + 1))),
        conj (modKernel V W (χ ϑ n) (χ ϑ (n + 1)) (triangleModulus false ϑ) Ψ Φ g h) =
          τ ϑ * modKernel W V (χ ϑ (n + 1)) (χ ϑ n) (triangleModulus false ϑ)
            (D.fourierDatum false ϑ Ψ) (flipPoly (D.gridSigns false (i + 1) 0 n)
              (D.gridSigns false i 0 (n + 1)) (Φ.map conj)) h
                (g * (1, D.reversalScalar false ϑ n)) := by
  intro V W χ
  choose τ h_norm h_swap using fun ϑ : D.MFoldTwist ↦
    exists_conj_modKernel_eq_swap (triangleModulus false ϑ) V W (χ ϑ n) (χ ϑ (n + 1))
  refine ⟨τ, .of_norm_sq_mul_card_pow_eq_one h_norm, fun ϑ ↦ ?_, h_swap⟩
  simpa using left_ne_zero_of_mul_eq_one (h_norm ϑ)

/-- In the triangle `z = false` (the twisted one), let `Φ` make an edge along the left pair from
`(i + 1, n)` to `(i, n + 1)` (`IsLeftPair`) and `Φ'` in the other direction (`IsReversedPair`). The
adjoint of `triangleTransposedLift` with `Φ` and datum `Ψ`, from forms at `(i, n + 1)` to forms at
`(i + 1, n)`, is `c ϑ` times the following map: right translation (`triangleRep`) by the inverse of
the scalar matrix `reversalScalar`, then `triangleReversedLift` with `Φ'` and `fourierDatum Ψ`, the
Fourier transform of the conjugate of `Ψ`. Here `‖c ϑ‖²` is a constant times a fixed power of the
norm of the modulus Q of the twist `ϑ`. -/
lemma exists_inner_triangleTransposedLift_eq {P : Parameters} (D : Data P) {i n : ℕ}
    {Φ : D.EdgePoly false n (n + 1)} {Φ' : D.EdgePoly false (n + 1) n}
    (hΦ : D.IsLeftPair false i n Φ) (hΦ' : D.IsReversedPair false i n Φ') :
    ∃ c : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower c 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (x : D.TriangleForm false i (n + 1))
          (y : D.TriangleForm false (i + 1) n),
        ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ =
          c ϑ * ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
            (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)⟫ := by
  -- Reverse the kernel of the descent, and trade the transposed polynomial for `Φ'` and `κ`.
  obtain ⟨turn, h_turn_modulus, -, h_turn⟩ := D.exists_conj_modKernel_leftPair_eq i n
  let Q : D.EdgePoly false (n + 1) n :=
    flipPoly (D.gridSigns false (i + 1) 0 n) (D.gridSigns false i 0 (n + 1)) (Φ.map conj)
  obtain ⟨κ, hκ⟩ := hΦ'.petersson_lift_eq_mul_inner_modTransposedLift Q
  refine ⟨turn * fun _ ↦ conj κ, by simpa using h_turn_modulus.mul (.const (conj κ)),
    fun ϑ Ψ x y ↦ ?_⟩
  let u : Gf D.E (D.GridIndex false 0 n) := D.reversalScalar false ϑ n
  let y' : D.TriangleForm false (i + 1) n := D.triangleRep false (i + 1) n u⁻¹ y
  -- `L` is the lift of the conjugate of `x` along the reversed pair
  let L : New.G D.E (D.gridSigns false (i + 1) 0 n) → ℂ := Space.lift
    (pairThetaKer (D.gridSpace i false 0 (n + 1)) (D.gridSpace (i + 1) false 0 n)
      (D.leftPairChar false ϑ i (D.GridIndex false 0 (n + 1)))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 n)))
    (modDatum _ _ (triangleModulus false ϑ) (D.fourierDatum false ϑ Ψ) (Fock.polyVector _ Q))
    (star x.val)
  have h_conj (g : New.G D.E (D.gridSigns false (i + 1) 0 n)) :
      conj ((D.triangleTransposedLift false ϑ i n Φ Ψ x).val g) = turn ϑ * L (g * (1, u)) := by
    refine (congrArg conj (hΦ.modTransposedLift_apply _ _ ϑ Ψ x g)).trans ?_
    simp [L, Q, u, lift_modDatum_apply, ← integral_conj, h_turn, mul_assoc, integral_const_mul]
  have h_trade : (D.gridSpace (i + 1) false 0 n).petersson y'.val (star L) =
      κ * ⟪D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ) y', x⟫ :=
    hκ ϑ _ _ (triangleModulus false ϑ) (D.fourierDatum false ϑ Ψ) x y'
  calc ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫
      = ⟪formRep _ _ u⁻¹ (D.triangleTransposedLift false ϑ i n Φ Ψ x), y'⟫ :=
        (inner_formRep u⁻¹ _ y).symm
    _ = turn ϑ * (D.gridSpace (i + 1) false 0 n).petersson (star L) y'.val := by
      simp [inner_eq_petersson, petersson, formRep_apply, h_conj, mul_assoc, integral_const_mul,
        Prod.mk_one_one]
    _ = turn ϑ * conj κ * ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
      y'⟫ := by
      rw [← conj_petersson, h_trade, map_mul, inner_conj_symm, mul_assoc]

/-- In the triangle `z = false` (the twisted one), let `Φ` make an edge along the left pair from
`(i + 1, n)` to `(i, n + 1)` (`IsLeftPair`) and `Φ'` in the other direction (`IsReversedPair`).
Right translation (`triangleRep`) by the inverse of the scalar matrix `reversalScalar`, followed by
`triangleReversedLift` with `Φ'` and `fourierDatum Ψ`, the Fourier transform of the conjugate of
`Ψ`, is `c ϑ` times the adjoint of `triangleTransposedLift` with `Φ` and `Ψ`. Here `‖c ϑ‖²` is a
constant times a fixed power of the norm of the modulus Q of the twist `ϑ`. -/
lemma exists_inner_triangleReversedLift_eq {P : Parameters} (D : Data P) {i n : ℕ}
    {Φ : D.EdgePoly false n (n + 1)} {Φ' : D.EdgePoly false (n + 1) n}
    (hΦ : D.IsLeftPair false i n Φ) (hΦ' : D.IsReversedPair false i n Φ') :
    ∃ c : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower c 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (x : D.TriangleForm false i (n + 1))
          (y : D.TriangleForm false (i + 1) n),
        ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
            (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)⟫ =
          c ϑ * ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ := by
  -- Write `Φ'` as the transpose of the conjugate of some `Q`, reverse the kernel, and trade `Q` for
  -- `Φ`.
  obtain ⟨Q, hQ⟩ :=
    exists_flipPoly_map_conj_eq (D.gridSigns false (i + 1) 0 n) (D.gridSigns false i 0 (n + 1)) Φ'
  obtain ⟨turn, h_turn_modulus, h_turn_ne, h_turn⟩ := D.exists_conj_modKernel_leftPair_eq i n
  obtain ⟨κ, hκ⟩ := hΦ.petersson_lift_eq_mul_inner_modTransposedLift Q
  refine ⟨turn⁻¹ * fun _ ↦ κ, by simpa using h_turn_modulus.inv.mul (.const κ),
    fun ϑ Ψ x y ↦ ?_⟩
  let A : D.TriangleForm false i (n + 1) :=
    D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
    (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)
  -- `L` is the lift of the conjugate of `y` along the left pair, with the polynomial `Q`
  let L : New.G D.E (D.gridSigns false i 0 (n + 1)) → ℂ := Space.lift
    (pairThetaKer (D.gridSpace (i + 1) false 0 n) (D.gridSpace i false 0 (n + 1))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 n))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 (n + 1))))
    (modDatum _ _ (triangleModulus false ϑ) Ψ (Fock.polyVector _ Q)) (star y.val)
  have h_conj (h : New.G D.E (D.gridSigns false i 0 (n + 1))) :
      conj (L h) = turn ϑ * A.val h := by
    -- write both sides as integrals, conjugate under the integral and reverse the kernel
    refine .trans ?_ (congrArg _ (hΦ'.modTransposedLift_formRep_inv_apply _ _ ϑ _ _ y h).symm)
    simp [L, lift_modDatum_apply, ← integral_conj, h_turn, hQ, mul_assoc, integral_const_mul]
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, eq_inv_mul_iff_mul_eq₀ (h_turn_ne ϑ)]
  calc turn ϑ * ⟪x, A⟫ = (D.gridSpace i false 0 (n + 1)).petersson x.val (star L) := by
        simp [inner_eq_petersson, petersson, h_conj, mul_left_comm _ (turn ϑ), integral_const_mul]
    _ = κ * ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ :=
      hκ ϑ _ _ (triangleModulus false ϑ) Ψ y x

/-- Let `i + n < D.m`, the number of lifts of the data `D`. The theta lift `triangleLift` for the
twist `ϑ`, from forms at the node `(i, n)` of the triangle `z` to forms at `(i, n + 1)`, commutes up
to a scalar of absolute value `1` with the right translations (`triangleRep`) by the inverses of the
scalar matrices `reversalScalar` in the finite adelic unitary groups of the two nodes. -/
lemma exists_triangleLift_reversalScalar_eq {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) {i n : ℕ} (h_lt : i + n < D.m) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ y : D.TriangleForm z i n,
      D.triangleLift z ϑ i n (D.triangleRep z i n (D.reversalScalar z ϑ n)⁻¹ y) =
        η • D.triangleRep z i (n + 1) (D.reversalScalar z ϑ (n + 1))⁻¹
          (D.triangleLift z ϑ i n y) := by
  -- The central pair acts on the datum of the lift through the character `pairChar`, so the lift
  -- intertwines the two translations up to a value of that character.
  have h_arrow := (D.isEdgeFamily_triangleKernel z h_lt).isArrow_lift (D.gridSpace i z 0 n)
    (D.gridSpace i z 0 (n + 1)) (pointDatum (triangleModulus z ϑ).ResidueRing) ϑ
  obtain ⟨η, hη, h_law⟩ : ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ f : D.TriangleForm z i n,
      D.triangleRep z i (n + 1) (D.reversalScalar z ϑ (n + 1)) (D.triangleLift z ϑ i n f) =
        η • D.triangleLift z ϑ i n (D.triangleRep z i n (D.reversalScalar z ϑ n) f) :=
    ⟨pairChar _ _ _, Circle.norm_coe _, h_arrow.formRep_formLift_of_eq_smul
      (pairWeil_flipScalar (𝔪 := triangleModulus z ϑ) ..)⟩
  refine ⟨η, hη, fun y ↦ ?_⟩
  apply ((D.triangleRep z i (n + 1)).apply_bijective (D.reversalScalar z ϑ (n + 1))).injective
  rw [h_law, map_smul, Representation.self_inv_apply, Representation.self_inv_apply]

/-- The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one),
for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts
`triangleTransposedLift` go from `(i, j + 1)` to `(i + 1, j)` and are formed with polynomials `Φ₀`,
`Φ₁` that make edges along the left pairs at `(i, n)`, `(i, n + 1)` (`IsLeftPair`). Let `x'` be the
image of `x` under the adjoint of `triangleLift` from `(i, n + 1)` to `(i, n + 2)`. Take the
transposed lift of `x` with `nextDatum Ψ`, the extension of the datum `Ψ` to the next column, and
apply the adjoint of `triangleLift` from `(i + 1, n)` to `(i + 1, n + 1)`. Up to a factor
`conj (κ ϑ)` this is the transposed lift of `x'` with `Ψ`, where `‖κ ϑ‖²` is a constant times a
fixed power of the norm of the modulus Q of the twist `ϑ` (`HasAbsUpToNormPower κ 1`). -/
theorem exists_triangleTransposedLift_adjoint_comm_oai {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly false n (n + 1)}
    {Φ₁ : D.EdgePoly false (n + 1) (n + 1 + 1)} (h_pair₀ : D.IsLeftPair false i n Φ₀)
    (h_pair₁ : D.IsLeftPair false i (n + 1) Φ₁) :
    ∃ κ : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower κ 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1))
          (x : D.TriangleForm false i (n + 1 + 1)) (x' : D.TriangleForm false i (n + 1)),
        (∀ y : D.TriangleForm false i (n + 1), ⟪D.triangleLift false ϑ i (n + 1) y, x⟫ = ⟪y, x'⟫) →
        ∀ y : D.TriangleForm false (i + 1) n, ⟪D.triangleTransposedLift false ϑ i n Φ₀ Ψ x', y⟫ =
          κ ϑ * ⟪D.triangleTransposedLift false ϑ i (n + 1) Φ₁ (nextDatum Ψ) x,
            D.triangleLift false ϑ (i + 1) n y⟫ := by
  -- Turn the first descent into a reversed lift, commute it with the lift, and turn it back.
  obtain ⟨Φ₀', h_rev₀⟩ := D.exists_isReversedPair (i := i) (n := n) false h_lt.le
  obtain ⟨Φ₁', h_rev₁⟩ := D.exists_isReversedPair false h_lt
  obtain ⟨c₀, hc₀, h_descent⟩ := D.exists_inner_triangleTransposedLift_eq h_pair₀ h_rev₀
  obtain ⟨c₁, hc₁, h_ascent⟩ := D.exists_inner_triangleReversedLift_eq h_pair₁ h_rev₁
  obtain ⟨γ, hγ, h_comm⟩ := D.exists_triangleLift_triangleReversedLift_comm h_lt h_rev₀ h_rev₁
  choose η hη h_shift using fun ϑ : D.MFoldTwist ↦
    D.exists_triangleLift_reversalScalar_eq (i := i + 1) (n := n) false ϑ (by lia)
  have hη' : D.HasAbsUpToNormPower η 1 := ⟨1, 0, by simp [hη]⟩
  refine ⟨c₀ * γ * η * c₁, by simpa using ((hc₀.mul hγ).mul hη').mul hc₁,
    fun ϑ Ψ x x' h_adj y ↦ ?_⟩
  let A₀ : D.TriangleForm false (i + 1) n →ₗ[ℂ] D.TriangleForm false i (n + 1) :=
    D.triangleReversedLift false ϑ i n Φ₀' (D.fourierDatum false ϑ Ψ)
  let A₁ : D.TriangleForm false (i + 1) (n + 1) →ₗ[ℂ] D.TriangleForm false i (n + 1 + 1) :=
    D.triangleReversedLift false ϑ i (n + 1) Φ₁' (D.fourierDatum false ϑ (nextDatum Ψ))
  let y' : D.TriangleForm false (i + 1) n :=
    D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y
  calc ⟪D.triangleTransposedLift false ϑ i n Φ₀ Ψ x', y⟫ = c₀ ϑ * ⟪x', A₀ y'⟫ := h_descent ϑ Ψ x' y
    _ = c₀ ϑ * ⟪x, D.triangleLift false ϑ i (n + 1) (A₀ y')⟫ := by
      rw [← inner_conj_symm x', ← h_adj, inner_conj_symm]
    _ = c₀ ϑ * (γ ϑ * ⟪x, A₁ (D.triangleLift false ϑ (i + 1) n y')⟫) := by rw [h_comm]
    _ = c₀ ϑ * (γ ϑ * (η ϑ * (c₁ ϑ * ⟪D.triangleTransposedLift false ϑ i (n + 1) Φ₁ (nextDatum Ψ) x,
          D.triangleLift false ϑ (i + 1) n y⟫))) := by
      rw [h_shift, map_smul, inner_smul_right, h_ascent]
    _ = _ := by simp only [Pi.mul_apply, mul_assoc]

end Data

end New

end TriangleArrows

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.LevelPlaces

attribute [-simp] Bool.cond_eq_ite
attribute [local simp] Bool.cond_true Bool.cond_false

end New.Data

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Data.exists_triangleTransposedLift_adjoint_comm_oai := @GRHReadable.New.Data.exists_triangleTransposedLift_adjoint_comm_oai
