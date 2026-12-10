-- Prove2me | solution 1 for GRHReadable.New.Selmer.denominatorLe_clearingBound
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:19:29.959691+00:00
-- url     : https://prove2.me/submissions/d3846d04-7059-4df0-8839-9250e973731b

import Mathlib
import Definitions.hex_9c.hex_ba.Def_GRHReadableT188
import Theorems.hex_0d.hex_6f.Thm_GRHReadable_New_Hall_classInner_evalGL
import Theorems.hex_0b.hex_ac.Thm_GRHReadable_New_IsChar_mem_virtualChars
import Theorems.hex_25.hex_48.Thm_GRHReadable_New_IsLabel_isIrreducibleChar_labelChar
import Theorems.hex_19.hex_0f.Thm_GRHReadable_New_Selmer_IsFormOfType_isRepOfType_normalisedRep
import Theorems.hex_c2.hex_73.Thm_GRHReadable_New_Selmer_exists_ellVal_le_and_diagOp_mem_ellIntegralForms
import Theorems.hex_f9.hex_82.Thm_GRHReadable_New_Selmer_exists_heckePolyOnForms_eq_zero
import Theorems.hex_89.hex_af.Thm_GRHReadable_New_Selmer_normalisedRep_quadratic_on_inertia
import Theorems.hex_85.hex_d6.Thm_GRHReadable_New_rankInner_labelChar

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.PAdicGauge
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The p-adic gauge of algebraic forms, class sums, and integral forms of a level

Fix a prime `p` and a map `ιₚ : ℂ →+* ℂ_[p]`, written ι in prose and given by the instance
`[ι : PadicPlace p]`. The gauge `New.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a
coordinate of `g⁻¹ ι(ξ)`, for a finite adelic unitary point `g` acting in weight `(κ, e)`. It
measures the `p`-integrality of the values of algebraic forms (`New.AlgForm`). The file proves
invariance properties of the gauge, bounds the forms `New.deltaForm` on `New.stdSpace E n` that are
supported on one double coset, bounds class sums over `Γ \ G / K`, and studies the sizes of
algebraic forms whose level is cut out at finitely many split places.

## Main definitions and results

* `New.exists_mul_mem_integralAbove`: a rational point moves `g` to a point integral above `p`.
* `New.LevelPlaces.LevelForm`: forms of weight (κ, e) on which the level `New.levelOf` of H acts
  through χ, a finite-dimensional inner product space under the class sum of the Gram pairing.
* `New.gramForm_mem_embValRing`: the Gram pairing of two vectors of gauge at most one, for
  `ι ∘ conj` and for `ι`, is integral; `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`: so is
  the inner product of two such forms, after multiplication by a common multiple of the orders of
  the stabilisers.
* `New.LevelPlaces.LevelForm.valueCoord`, `New.LevelPlaces.LevelForm.valueMetric`: coordinates of a
  form in which the inner product has a rational matrix, if the classes have no nontrivial
  automorphisms.
* `New.Rows.weylGauge_classSum_le_one`: `p`-integrality (gauge `New.weylGauge` at most one) passes
  to the class sum after multiplication by a common multiple of the orders of the stabilisers.

Notions from other files:
* `New.weylGauge`: at the infinite place τ, g⁻¹ acts through its component at the prime induced by
  the embedding x ↦ ι(Φ_τ(x̄)) of E into ℂ_p.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.integralAbove`: the subgroup of finite adelic unitary points whose components at all primes
  above p are integral invertible matrices.
* `New.classSum`: the class sum of f, that is, the sum over the double cosets c in Γ\G/K of
  f(g_c)/#(Γ ∩ g_c K g_c⁻¹), with g_c a chosen representative; `New.classAut` is Γ ∩ gKg⁻¹.
* `New.stdLevel`: K₀ = G_f ∩ GL_n(Ô), the stabiliser of the standard lattice in the finite adelic
  unitary group G_f = `New.Gf`; `New.maxCompactAt n w` is its part supported at w and w̄.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

noncomputable section

/-!
## Invariance of the gauge, integral forms, weak approximation above p

* `New.GaugeLe`, `New.integralFormsAt`: bounds for forms, and the module of integral forms over the
  valuation ring `New.embValRing` of `ι`.
-/

namespace New

open _root_.NormedField _root_.GRHReadable.New.Space _root_.IsUltrametricDist _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function
open _root_.NumberField (InfinitePlace)

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {p : ℕ} [Fact p.Prime]
  (g d : Gf E n) {k : Gf E n}

/-! ### Weak approximation above `p` and properties of the gauge -/

variable [ι : PadicPlace p] {ξ : WeylIndex n κ → ℂ}

/-! ### Integral forms -/

/-- If the values of an algebraic form `φ` at the points integral above `p` have `ι`-integral
coordinates, then `φ g` has gauge at most `1` at `g` for every `g`. -/
lemma weylGauge_le_one_of_integralAbove (φ : AlgForm (E := E) n κ e)
    (h_coord : ∀ g ∈ integralAbove n p, ∀ i : WeylIndex n κ, ‖ιₚ (φ.val g i)‖ ≤ 1) (g : Gf E n) :
    weylGauge κ e g (φ.val g) ≤ 1 := by
  -- Move `g` by a rational `γ` to an element integral above `p`; the gauge does not change.
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1
  have h_equivariant : φ.val ((stdSpace E n).embFin γ * g) =
      (stdSpace E n).weightRep κ e γ (φ.val g) := φ.property.2 γ g
  rw [← weylGauge_embFin g γ, ← h_equivariant]
  exact (weylGauge_le_one_iff _ hγ).2 (h_coord _ hγ)

end New

/-!
## Classes at a level and the gauge of delta forms

* `New.StdClasses`: the set of classes `Γ \ G_f / K` at a level `K`, where `G_f = New.Gf E n` is the
  finite adelic group and `Γ` is the image of its rational points.
* `New.Rows.weylGauge_deltaForm_le`: the values of the delta form made from `v` at `x` have gauge at
  most the gauge of `v` at `x`.
* `New.Rows.weylNormSq_deltaForm_le`: after any automorphism `σ` of `ℂ`, the values of the delta
  form have squared norm at most `#Aut(x)²` times that of `σ ∘ v`.
-/

/-!
## Algebraic forms of a level: class sum metrics and integral forms

Algebraic forms on the standard definite space `New.stdSpace` whose level is cut out at finitely
many split places, and their sizes under the automorphisms of ℂ and the embeddings ℂ → ℂ_l.

* `New.LevelPlaces`: two finite families of split places; `New.fockLetters`, `New.letterPoly`:
  substitution of sums of variables into the polynomial of a vector of weight κ.
* `New.LevelPlaces.LevelForm.innerAt`, `New.LevelPlaces.LevelForm.norm_map_inner_le`: the pairing
  after an automorphism σ of ℂ, and Cauchy–Schwarz for σ of the inner product.
* `New.LevelPlaces.LevelForm.integralForms`, `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`:
  forms integral at j : ℂ → ℂ_l, and integrality of their inner products.

A form takes values in coordinate vectors indexed by `New.WeylIndex`, paired by the integer matrix
`New.weylGram`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.MvPolynomial _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.GRHReadable.New.«GL» _root_.GRHReadable.Finset _root_.Finset

namespace LevelPlaces

end LevelPlaces

end New

/-!
## Integrality and size of class sums

Arithmetic of class sums `New.classSum Γ K f = ∑ f g / #Aut g` over `Γ \ G / K`, for functions with
values in a weight module `New.WeylIndex V κ → ℂ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CharacterTheory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Representation end GRHReadable.Representation
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of finite groups: averages, virtual characters and central projections

This file sets up the character theory of a finite group `G` that is used for the characters of
`GL n` over a finite field. From Wedderburn's theorem it derives criteria for irreducibility.

## Main definitions and results

* `New.IsIrreducibleChar`: characters of norm one that satisfy the convolution identity with every
  class function.
* `New.virtualChars S G`: the `S`-span of the characters, a subalgebra of `G → ℂ`; for `S = ℤ` these
  are the virtual characters, for `S = ℕ` the characters (`New.isChar_of_mem_virtualChars`).
* `New.IsCentralProj`: central idempotents e of the group algebra ℂ[H] of any group H. Their
  coefficients are class functions; 1 − e, the image of e under a ring endomorphism of ℂ and tensor
  products are again central idempotents.
* `New.IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast`,
  `New.IsClassFunction.mem_virtualChars`, `New.IsClassFunction.exists_eq_mul_groupAlgElem_mul`:
  criteria for a class function `f` to be an irreducible character, for `f` to be a combination of
  characters with coefficients in a given semiring, and for an element of `ℂ[G]` to be recovered
  from its product with `New.groupAlgElem f`. They are collected in
  `New.isIrreducibleChar_and_mem_virtualChars_and_exists_mul`.
* `New.IsCentralProj.isChar_card_mul_coeff`: for a central idempotent `e` of `ℂ[G]`, the function
  `g ↦ |G| · e(g)` is a character. Its pairing with any character is the rank of an idempotent, so a
  natural number. It is the character of a representation of dimension at most `|G|`
  (`New.IsCentralProj.exists_character_eq_and_finrank_le_card`), so the coefficients of `e` have
  norm at most `1` (`New.IsCentralProj.norm_coeff_le_one`).
* `New.IsCentralProj.self_adjoint`, `New.IsCentralProj.sum_norm_sq_conv_le`: a central idempotent of
  `ℂ[G]` acts self-adjointly for every `G`-invariant form that is sesquilinear for `σ⁻¹ ∘ conj ∘ σ`,
  complex conjugation transported along an automorphism `σ` of `ℂ`. So it acts as an orthogonal
  projection in every unitary representation. Hence convolution with it does not increase `ℓ²`
  norms.
-/

noncomputable section

/-!
## Averages, inner products, characters and group algebra elements

The basic definitions: `New.finMean`, `New.classInner`, `New.groupAlgElem` (a function `f` as the
element `∑ g, f g • g` of the group algebra), `New.IsChar`, `New.IsClassFunction` and
`New.IsIrreducibleChar`.
-/

namespace New

/-!
## Averages of complex functions on finite sets

`New.finMean f` is the mean of a complex function on a finite type.
-/

section Average

open _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

attribute [local instance low] Fintype.ofFinite

variable {α β : Type*} {ι : Type*} [Finite α] [Finite β] {f : α → ℂ} {g : β → ℂ}

omit [Finite α] in
lemma finMean_eq [Fintype α] : finMean f = (∑ x : α, f x) / Fintype.card α := by
  rw [finMean, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

@[simp]
lemma finMean_const_mul (c : ℂ) : finMean (fun x : α ↦ c * f x) = c * finMean f := by
  simp [finMean_eq, mul_div, mul_sum]

@[simp]
lemma finMean_const [Nonempty α] (c : ℂ) : finMean (fun _ : α ↦ c) = c := by
  simp [finMean_eq]

lemma finMean_equiv (e : β ≃ α) (hfg : ∀ x : β, f (e x) = g x) : finMean f = finMean g := by
  simp [finMean_eq, ← hfg, card_congr e, Equiv.sum_comp]

end Average

/-!
## Characters and the algebra of virtual characters

* `New.IsChar.exists_sum_addChar_zpowers`: on a cyclic subgroup a character is a sum of linear
  characters; hence `New.IsChar.apply_inv`, `New.IsChar.isIntegral`, `New.IsChar.norm_apply_le` and
  `New.IsChar.star`.
-/

section VirtualCharacters

open _root_.ComplexConjugate _root_.Submodule _root_.GRHReadable.AddChar _root_.AddChar _root_.LinearMap _root_.IsMulCommutative _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup

attribute [local instance low] Fintype.ofFinite

variable {S : Type*} [CommSemiring S] [Algebra S ℂ]
  {G : Type*} [Group G] {χ ψ f : G → ℂ}

/-! ### The algebra spanned by the characters -/

/-- The zero function is a character, that of the zero representation. -/
lemma isChar_zero : IsChar (0 : G → ℂ) :=
  ⟨.of (Representation.trivial ℂ G PUnit), funext fun _ ↦ (trace ℂ PUnit).map_zero⟩

/-- The sum of two characters is a character, that of the direct sum. -/
lemma IsChar.add (hχ : IsChar χ) (hψ : IsChar ψ) : IsChar (χ + ψ) := by
  obtain ⟨V, rfl⟩ := hχ
  obtain ⟨W, rfl⟩ := hψ
  exact ⟨.of (.prod V.ρ W.ρ), funext fun g ↦ trace_prodMap' (V.ρ g) (W.ρ g)⟩

lemma isChar_of_mem_virtualChars (hf : f ∈ virtualChars ℕ G) : IsChar f := by
  -- The characters form an additive submonoid, which is therefore its own `ℕ`-span.
  let M : AddSubmonoid (G → ℂ) := ⟨⟨{χ : G → ℂ | IsChar χ}, IsChar.add⟩, isChar_zero⟩
  have h_span : f ∈ (span ℕ (M : Set (G → ℂ))).toAddSubmonoid := hf
  rwa [span_nat_eq] at h_span

/-! ### Properties of a character -/

lemma IsChar.comp (hχ : IsChar χ) {H : Type*} [Group H] (p : H →* G) : IsChar (χ ∘ p) := by
  obtain ⟨V, rfl⟩ := hχ
  exact ⟨.of (V.ρ.comp p), rfl⟩

variable [Finite G]

lemma IsChar.exists_finMean_eq_natCast (hχ : IsChar χ) : ∃ m : ℕ, finMean χ = m := by
  -- the average of a character is the dimension of the invariants
  obtain ⟨V, rfl⟩ := hχ
  use Module.finrank ℂ (Representation.invariants V.ρ)
  simp [finMean_eq, ← V.average_char_eq_finrank_invariants, div_eq_inv_mul]

/-- Fourier inversion on a finite abelian group `A`: a function `φ : A → ℂ` is the sum of the
characters `l` of `A`, weighted by the averages of `x ↦ φ x * l (-x)`. -/
lemma sum_finMean_mul_addChar {A : Type*} [AddCommGroup A] [Finite A] (φ : A → ℂ) (a : A) :
    ∑ l : AddChar A ℂ, finMean (fun x : A ↦ φ x * l (-x)) * l a = φ a := by
  classical
  calc ∑ l : AddChar A ℂ, finMean (fun x : A ↦ φ x * l (-x)) * l a
      = (Fintype.card A : ℂ)⁻¹ * ∑ x : A, φ x * ∑ l : AddChar A ℂ, l (-x + a) := by
        simp only [finMean_eq, div_eq_inv_mul, map_add_eq_mul, mul_sum, sum_mul, mul_assoc]
        exact sum_comm
    -- orthogonality: `∑ l, l y` is the order of `A` if `y = 0`, and `0` otherwise
    _ = φ a := by simp [field, sum_apply_eq_ite, neg_add_eq_zero]

/-- On the cyclic subgroup `zpowers g` generated by `g`, a character `χ` of `G` is the sum of the
linear characters `l` of that subgroup (written additively) with multiplicities `m l : ℕ`. -/
lemma IsChar.exists_sum_addChar_zpowers (hχ : IsChar χ) (g : G) :
    ∃ m : AddChar (Additive (zpowers g)) ℂ → ℕ, ∀ (u : G) (hu : u ∈ zpowers g),
      ∑ l : AddChar (Additive (zpowers g)) ℂ, m l • l (Additive.ofMul ⟨u, hu⟩) = χ u := by
  -- The Fourier coefficient of `l` in the restriction of `χ` to `zpowers g` is the average of the
  -- character `χ * l⁻¹` of that group, a natural number.
  have h_nat (l : AddChar (Additive (zpowers g)) ℂ) :
      ∃ m : ℕ, finMean (fun x : Additive (zpowers g) ↦ χ x.toMul * l (-x)) = m := by
    have h_res : IsChar fun x : zpowers g ↦ χ x := hχ.comp (zpowers g).subtype
    have h_inv : IsChar fun x : zpowers g ↦ l (-Additive.ofMul x) :=
      isChar_monoidHom
        { toFun x := l (-Additive.ofMul x)
          map_one' := by simp
          map_mul' x y := by simp [map_add_eq_mul, mul_comm] }
    obtain ⟨m, hm⟩ := (h_res.mul h_inv).exists_finMean_eq_natCast
    exact ⟨m, (finMean_equiv Additive.ofMul fun _ ↦ rfl).trans hm⟩
  choose m hm using h_nat
  refine ⟨m, fun u hu ↦ ?_⟩
  calc
    _ = ∑ l : AddChar (Additive (zpowers g)) ℂ,
        finMean (fun x ↦ χ x.toMul * l (-x)) * l (.ofMul ⟨u, hu⟩) := by simp [hm]
    _ = χ u := sum_finMean_mul_addChar (fun x : Additive (zpowers g) ↦ χ x.toMul) (.ofMul ⟨u, hu⟩)

lemma IsChar.apply_inv (hχ : IsChar χ) (g : G) : χ g⁻¹ = conj (χ g) := by
  -- on `zpowers g` the character is a sum of linear characters `l`, and `l (-x) = conj (l x)`
  obtain ⟨m, hm⟩ := hχ.exists_sum_addChar_zpowers g
  calc χ g⁻¹ = ∑ l : AddChar (Additive (zpowers g)) ℂ, m l • l (-.ofMul ⟨g, mem_zpowers g⟩) :=
        (hm g⁻¹ (inv_mem (mem_zpowers g))).symm
    _ = conj (χ g) := by simp [← hm g (mem_zpowers g), map_neg_eq_conj]

/-- The values of a character of a finite group are algebraic integers. -/
lemma IsChar.isIntegral (hχ : IsChar χ) (g : G) : IsIntegral ℤ (χ g) := by
  -- `χ g` is a sum of values of linear characters, which are roots of unity
  have h_root (l : AddChar (Additive (zpowers g)) ℂ) (x : Additive (zpowers g)) :
      IsIntegral ℤ (l x) := by
    have h_pow : l x ^ orderOf l = 1 := by rw [← pow_apply, pow_orderOf_eq_one, one_apply]
    exact .of_pow (orderOf_pos l) (by simp [h_pow, isIntegral_one])
  obtain ⟨m, hm⟩ := hχ.exists_sum_addChar_zpowers g
  rw [← hm g (mem_zpowers g)]
  exact IsIntegral.sum _ fun l _ ↦ (h_root l _).nsmul (m l)

/-- The complex conjugate of a character is a character, that of the dual representation. -/
lemma IsChar.star (hχ : IsChar χ) : IsChar fun g : G ↦ conj (χ g) := by
  simp only [← hχ.apply_inv]
  obtain ⟨V, rfl⟩ := hχ
  exact ⟨.of (.dual V.ρ), funext fun g ↦ by simp⟩

end VirtualCharacters

/-!
## Central projections of group algebras and their tensor products

* `New.piTensorElem`: the tensor product ⊗ x_i in ℂ[∏ G_i] of elements x_i of ℂ[G_i], for a finite
  index type ι. If every x_i is a central idempotent, so is ⊗ x_i
  (`New.IsCentralProj.piTensorElem`).
* `New.piTensorElem_apply_eq_zero`, `New.piTensorElem_mul_eq_zero`: a tensor product kills a vector,
  or another tensor product, as soon as one factor does.
-/

section CentralProjections

open _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Finsupp _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.Function _root_.Function

attribute [local instance low] Fintype.ofFinite

variable {ι : Type _} [Fintype ι] [DecidableEq ι]
  {G : ι → Type _} [∀ i : ι, Group (G i)] [∀ i : ι, Finite (G i)] {H : Type*} [Group H]
  {x : ∀ i : ι, ℂ[G i]} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ H V) {e : ℂ[H]} {ρ : Representation ℂ (∀ i : ι, G i) V}

lemma IsClassFunction.commute (he : IsClassFunction e.coeff) (x : ℂ[H]) : Commute x e := by
  have h_swap (t g : H) : e.coeff (g * t⁻¹) = e.coeff (t⁻¹ * g) := by
    simpa [mul_assoc] using he (t⁻¹ * g) t
  ext g
  simp only [coeff_mul_apply_left x e, coeff_mul_apply_right e x, h_swap, mul_comm]

/-- An element `e` of the group algebra of a finite group `H` acts in the representation `σ` as
the sum of the operators `σ s` weighted by the coefficients of `e`. -/
lemma asAlgebraHom_eq_sum [Fintype H] : σ.asAlgebraHom e = ∑ s : H, e.coeff s • σ s := by
  simp [asAlgebraHom_def, MonoidAlgebra.lift_apply, sum_fintype]

lemma IsCentralProj.isIdempotentElem (h : IsCentralProj e) : IsIdempotentElem e := h.left

lemma IsCentralProj.isClassFunction (h : IsCentralProj e) : IsClassFunction e.coeff := h.right

/-- Two tensor products multiply to zero as soon as their factors in one place `i` do. -/
lemma piTensorElem_mul_eq_zero {y : (i : ι) → ℂ[G i]} (i : ι) (h_mul : x i * y i = 0) :
    piTensorElem x * piTensorElem y = 0 := by
  ext s
  simpa [← map_mul] using
    prod_eq_zero (f := fun j ↦ (x j * y j).coeff (s j)) (mem_univ i) (by simp [h_mul])

namespace IsCentralProj

/-- Applying a ring endomorphism `σ` of `ℂ` to the coefficients of a central idempotent `e` of
`ℂ[H]` (`H` any group) gives a central idempotent. -/
lemma map (h : IsCentralProj e) (σ : ℂ →+* ℂ) : IsCentralProj (mapRingHom H σ e) :=
  ⟨h.isIdempotentElem.map (mapRingHom H σ), fun g x ↦ by simp [h.isClassFunction g x]⟩

lemma piTensorElem (h : ∀ i : ι, IsCentralProj (x i)) : IsCentralProj (New.piTensorElem x) := by
  have h_idem : IsIdempotentElem x := funext fun i ↦ (h i).isIdempotentElem
  exact ⟨h_idem.map New.piTensorElem, fun g s ↦ by simp [(h _).isClassFunction _ _]⟩

end IsCentralProj

end CentralProjections

/-!
## Irreducibility criteria and expansion of class functions

* `New.sum_mul_trace_block_eq_card_mul`, `New.classInner_eq_sum_of_eq_sum`: the trace computation
  behind the expansion of a class function in the block characters, and Parseval's identity.
* `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff`: `∑ g, conj (χ g) • g` acts as zero in `ρ` iff
  `χ` is orthogonal to the character of `ρ`. `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero` is a
  sufficient condition for `∑ g, χ (i g * s) • g` to act as zero, `i` a group homomorphism.
-/

section IrreducibleCharacters

open _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.ComplexConjugate _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.GRHReadable.Representation _root_.Representation

attribute [local instance low] Fintype.ofFinite

variable {G H V : Type*} [Group G] [Finite G] [Group H] {χ f : G → ℂ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {ρ : Representation ℂ G V}
  (Z : Type*) [CommSemiring Z] [Algebra Z ℂ]

section Blocks

variable {n : ℕ} {d : Fin n → ℕ} (e : ℂ[G] ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ)

omit [Finite G] in
/-- Let `e` identify `ℂ[G]` with a product of matrix algebras of sizes `d i`. There is a character
`χ` of degree `d i`, that of the dual of the `i`-th block, such that the `i`-th block of each
`y : G` has trace `χ y⁻¹`. -/
lemma exists_isChar_trace_block (i : Fin n) :
    ∃ χ : G → ℂ, IsChar χ ∧ χ 1 = d i ∧ ∀ y : G, (e (single y 1) i).trace = χ y⁻¹ := by
  let V : FDRep ℂ G := .of (dual (blockRepresentation e i))
  have hρ (y : G) : blockRepresentation e i y = toLin' (e (single y 1) i) := rfl
  refine ⟨V.character, ⟨V, rfl⟩, by simp [V], fun y ↦ ?_⟩
  simp [← trace_toLin'_eq, ← hρ, V, FDRep.character]

/-- Let `e` identify `ℂ[G]` with a product of matrix algebras. For a class function `φ` the element
`∑ g, φ g • g` is central, so each of its blocks under `e` is a scalar matrix. -/
lemma IsClassFunction.exists_block_eq_algebraMap {φ : G → ℂ} (hφ : IsClassFunction φ) (i : Fin n) :
    ∃ c : ℂ, e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) c := by
  have h_comm (A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) : Commute A (e (groupAlgElem φ)) := by
    simpa using (IsClassFunction.commute (e := groupAlgElem φ) hφ (e.symm A)).map e
  have h_center : e (groupAlgElem φ) i ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
    Subalgebra.mem_center_iff.2 fun A ↦ by simpa using congrFun (h_comm (Pi.single i A)).eq i
  exact (IsCentral.mem_center_iff ℂ).1 h_center

/-- Let `e` identify `ℂ[G]` with a product of matrix algebras (the blocks). If the `i`-th block of
`∑ g, φ g • g` is the scalar `c` and `χ` is a character such that the `i`-th block of each `y` has
trace `χ y⁻¹`, then `∑ x, conj (χ x) * φ (x * y) = c * χ y`. -/
lemma IsChar.sum_conj_mul_eq_of_block {φ : G → ℂ} {i : Fin n} {c : ℂ} (hχ : IsChar χ)
    (h_trace : ∀ y : G, (e (single y 1) i).trace = χ y⁻¹)
    (hc : e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) c) (y : G) :
    ∑ x : G, conj (χ x) * φ (x * y) = c * χ y := by
  classical
  have h_repr : ∑ x : G, φ (x * y) • single x (1 : ℂ) = groupAlgElem φ * single y⁻¹ 1 := by
    ext x
    simp [Finsupp.single_apply]
  calc
    _ = (e (∑ x : G, φ (x * y) • single x (1 : ℂ)) i).trace := by
      simp [-MonoidAlgebra.smul_single, h_trace, hχ.apply_inv, mul_comm (φ _)]
    _ = c * χ y := by simp [h_repr, -MonoidAlgebra.smul_single, hc, h_trace, algebraMap_eq_smul_one]

/-- Let `e` identify `ℂ[G]` with a product of matrix algebras (the blocks) of sizes `d i`. If the
`i`-th block of `∑ g, φ g • g` is the scalar `c i` for each `i`, then `|G| * φ g` is the sum over
`i` of `c i * d i` times the trace of the `i`-th block of `g⁻¹`. -/
lemma sum_mul_trace_block_eq_card_mul {φ : G → ℂ} {c : Fin n → ℂ}
    (hc : ∀ i : Fin n,
      e (groupAlgElem φ) i = algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) (c i)) (g : G) :
    ∑ i : Fin n, c i * (d i * (e (single g⁻¹ 1) i).trace) = Nat.card G * φ g := by
  classical
  -- Both sides are the trace of the left multiplication `L`, computed in the basis `b` of matrix
  -- units and in the group basis.
  let L : ℂ[G] →ₗ[ℂ] ℂ[G] := mulLeft ℂ (groupAlgElem φ * single g⁻¹ 1)
  let b : Module.Basis (Σ i : Fin n, Fin (d i) × Fin (d i)) ℂ ℂ[G] :=
    (Pi.basis fun i ↦ stdBasis ℂ (Fin (d i)) (Fin (d i))).map e.symm.toLinearEquiv
  calc ∑ i : Fin n, c i * (d i * (e (single g⁻¹ 1) i).trace)
      = traceAux ℂ b L := by
        simp [L, b, hc, traceAux, Matrix.trace, stdBasis, toMatrix_apply, ← mul_sum,
          Fintype.sum_prod_type, Fintype.sum_sigma, ← single_eq_of_single_single,
          algebraMap_eq_smul_one]
    _ = traceAux ℂ (basis G ℂ) L := by rw [traceAux_eq ℂ b (basis G ℂ)]
    _ = Nat.card G * φ g := by simp [L, traceAux, Matrix.trace, toMatrix_apply, basis]

end Blocks

variable (G) in
/-- A finite group has a finite family of characters in which every class function expands. -/
lemma exists_isExpansionFamily : ∃ (n : ℕ) (χ : Fin n → G → ℂ), IsExpansionFamily χ := by
  classical
  -- Wedderburn: `e` identifies `ℂ[G]` with a product of matrix algebras; `χ i` is the character of
  -- the dual of the `i`-th block, of degree `d i`, and that block of `y` has trace `χ i y⁻¹`.
  -- A class function `φ` acts by a scalar `c φ i` on the `i`-th block.
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ ℂ[G]
  choose χ hχ hχ_one hχ_trace using exists_isChar_trace_block e
  choose! c hc using fun φ (hφ : IsClassFunction φ) ↦ hφ.exists_block_eq_algebraMap e
  have h_translate (φ : G → ℂ) (hφ : IsClassFunction φ) (i : Fin n) (y : G) :
      classInner (χ i) (fun x ↦ φ (x * y)) = (Nat.card G : ℂ)⁻¹ * (c φ i * χ i y) := by
    rw [← (hχ i).sum_conj_mul_eq_of_block e (hχ_trace i) (hc φ hφ i) y, classInner, finMean,
      finsum_eq_sum_of_fintype, div_eq_inv_mul]
  have h_inner (φ : G → ℂ) (hφ : IsClassFunction φ) (i : Fin n) :
      classInner (χ i) φ = (Nat.card G : ℂ)⁻¹ * (c φ i * d i) := by
    simpa only [mul_one, hχ_one] using h_translate φ hφ i 1
  refine ⟨n, χ, hχ, fun i ↦ by simp [hχ_one, NeZero.pos], fun {φ} hφ i y ↦ ?_,
    fun {φ} hφ ↦ funext fun g ↦ ?_⟩
  · rw [h_translate φ hφ, h_inner φ hφ, hχ_one]
    ring
  · have h_trace : ∑ i : Fin n, c φ i * (d i * χ i g) = Nat.card G * φ g := by
      simpa only [hχ_trace, inv_inv] using sum_mul_trace_block_eq_card_mul e (hc φ hφ) g
    simp [h_inner φ hφ, mul_assoc, ← mul_sum, h_trace]

variable {Z} in
/-- Let `f` be a class function on a finite group `G`. If the inner product of every character with
`f` comes from the semiring `Z`, then `f` is a `Z`-combination of characters. -/
lemma IsClassFunction.mem_virtualChars (hf : IsClassFunction f)
    (h_coeff : ∀ χ : G → ℂ, IsChar χ → ∃ m : Z, classInner χ f = algebraMap Z ℂ m) :
    f ∈ virtualChars Z G := by
  -- Every coefficient of the expansion of `f` in characters comes from `Z`.
  obtain ⟨n, χ, hχ⟩ := exists_isExpansionFamily G
  rw [hχ.eq_sum hf]
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := h_coeff (χ i) (hχ.isChar i)
  simpa [hm] using Subalgebra.smul_mem _ (hχ.isChar i).mem_virtualChars m

end IrreducibleCharacters

end New

/-! ## Integrality of central projections -/

section ProjectionCharacter

open _root_.MonoidAlgebra _root_.LinearMap _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.Finset _root_.Finset

attribute [local instance low] Fintype.ofFinite

variable {G : Type*} [Group G] [Finite G] {e : ℂ[G]}

/-- If `e` is a central idempotent of the complex group algebra of a finite group `G`, then
`g ↦ |G| · e(g)`, with `e(g)` the coefficient of `g`, is the character of a finite-dimensional
representation of `G`. -/
lemma New.IsCentralProj.isChar_card_mul_coeff (h : IsCentralProj e) :
    IsChar fun g : G ↦ Nat.card G * e.coeff g := by
  -- The pairing of |G|·e with a character χ is the trace of e on a representation with character
  -- conj χ. As e acts there by an idempotent, this trace is a natural number, the rank.
  have h_class : IsClassFunction fun g ↦ Nat.card G * e.coeff g := by simp [h.isClassFunction _ _]
  -- A class function whose pairing with every character is in `ℕ` is an `ℕ`-combination of
  -- characters, hence a character.
  suffices h_nat : ∀ χ : G → ℂ, IsChar χ →
      ∃ m : ℕ, classInner χ (fun g ↦ Nat.card G * e.coeff g) = algebraMap ℕ ℂ m from
    isChar_of_mem_virtualChars (h_class.mem_virtualChars h_nat)
  intro χ hχ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : FDRep ℂ G, ρ.character = fun g ↦ starRingEnd ℂ (χ g) := hχ.star
  have h_trace :
      classInner χ (fun g ↦ Nat.card G * e.coeff g) = trace ℂ ρ (asAlgebraHom ρ.ρ e) := by
    simp [classInner, finMean, finsum_eq_sum_of_fintype, ← congrFun hρ, asAlgebraHom_eq_sum,
      FDRep.character, sum_div, mul_rotate']
  use Module.finrank ℂ (range (asAlgebraHom ρ.ρ e))
  rw [h_trace, (h.isIdempotentElem.map _).isProj_range.trace, eq_natCast]

end ProjectionCharacter

/-! ## Central projections as orthogonal projections -/

section CentralConvolution

open _root_.LinearMap _root_.LinearIsometryEquiv

namespace New.IsCentralProj

variable {G : Type*} [Group G] [Fintype G] {e : MonoidAlgebra ℂ G}

/-- Let `ρ` be a representation of a finite group `G` on a complex vector space `V` and `σ` a field
automorphism of `ℂ`. Let `B` be a `G`-invariant form on `V`, linear in the second argument and
semilinear for `σ⁻¹ ∘ conj ∘ σ` in the first. Then a central idempotent `e` of `ℂ[G]` is
self-adjoint for `B`: `B (e x) y = B x (e y)`. -/
lemma self_adjoint {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (he : IsCentralProj e) (σ : ℂ ≃+* ℂ)
    (B : V →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))] V →ₗ[ℂ] ℂ)
    (hB : ∀ (s : G) (x y : V), B (ρ s x) (ρ s y) = B x y) (x y : V) :
    B (ρ.asAlgebraHom e x) y = B x (ρ.asAlgebraHom e y) := by
  -- The coefficients of `σ e` are a character divided by `|G|`, so inversion conjugates them.
  -- Expand both sides over `G` and match the term of `s` with the term of `s⁻¹`.
  have h_coeff (s : G) : σ (e.coeff s⁻¹) = starRingEnd ℂ (σ (e.coeff s)) := by
    simpa using (he.map σ).isChar_card_mul_coeff.apply_inv s
  have h_adj (s : G) : B (ρ s x) y = B x (ρ s⁻¹ y) := by simp [← hB s x]
  have h_term (s : G) : B ((e.coeff s • ρ s) x) y = B x ((e.coeff s⁻¹ • ρ s⁻¹) y) := by
    simp [h_adj, ← h_coeff]
  simp only [asAlgebraHom_eq_sum, LinearMap.sum_apply, map_sum]
  exact Fintype.sum_equiv (.inv G) _ _ h_term

end New.IsCentralProj

end CentralConvolution

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.CosetDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalGL_detChar _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Descent of class functions along a coset and lifts from GL_n(k') ⋊ Gal(k'/k)

This file applies descent along a coset to `GL_n(k') ⋊ Gal(k'/k)` for an extension `k'/k` of finite
fields. Here functions on similarity classes of matrices (`New.Hall k`) are multiplied by parabolic
induction. It defines lifts of such functions from `k` to `k'` and proves that they are stable under
differences and products. It then shows that the eigenvalue sums `New.Hall.brauerLift k θ` have
virtual lifts.

## Main definitions and results

* `New.DescendsTo Φ X`: a function Φ on GL_n(k') ⋊ Gal(k'/k) (`New.GalSemidirect`) descends to X,
  that is, Φ(s) = X(s^{ord σ}) on the coset of each σ whose fixed field is the field of X.
* `New.Lift Z F F'`: in each rank, some `Z`-combination of characters of `GL_n(k') ⋊ Gal(k'/k)`
  descends to `F` over `k` and to `F'` over `k'`.
* `New.Lift.sub`, `New.Lift.mul`, `New.Lift.mulMoebius`,
  `New.Lift.rankPart_mulMoebius_mul_constOne`: lifts are stable under differences, under the
  product, and under pointwise multiplication by the inverse μ (`moebius`; `F.mulMoebius` is F·μ) of
  the constant function 1.
* `New.exists_torus_induced_descendsTo`: the character induced from (k' ⊗ L)ˣ ⋊ Gal(k'/k), for
  [L:k] = m, descends to C_θ·μ over k, where C_θ = `New.Hall.greenCuspidal` k θ.
* `New.exists_lift_brauerLift`: the eigenvalue sum `β_θ = New.Hall.brauerLift k θ` has a virtual
  lift. It is obtained from `New.exists_torus_induced_descendsTo` by recursion on the rank and
  `β_θ = −C_θ ∗ 𝟙`.

Notions from other files:
* `New.Hall.constOne`: The complex-valued function on classes of endomorphisms that takes the value
  1 on every class, in every dimension.
* `New.Hall.rankPart`: The function on similarity classes equal to F on classes of dimension n and
  zero on the others.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsRootChoice` (`Lib.LocalGL.Shintani.CosetRootChoice`): a conjugation-equivariant choice of
  `(ord σ)`-th roots over `σ`.
* `New.induceClassFn` (`Lib.LocalGL.Shintani.CosetRootChoice`): induction of class functions
  along `ρ` over `Γ`.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

namespace New

/-!
## Descent from GL_n(k') ⋊ Gal(k'/k) and lifts under products

`F.evalGL` is the restriction of a function `F` in `New.Hall k` to one `GL_n(k)`, and
`New.virtualChars Z G` is the `Z`-span of the characters of `G`. For levels `b : n → ι`,
`parabolic b` is the subgroup of block upper triangular matrices and `blockHom b i` takes the
diagonal block of level `i`.
-/

section CharacterLifts

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.Hall _root_.SemidirectProduct _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.Submodule

variable {k k' Z : Type*} {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} {n : Type*} [Fintype n] [DecidableEq n]
  {Φ : GalSemidirect k k' n → ℂ} (X : Hall k₀)

/-- The restriction `F.evalGL` of a function on similarity classes to `GL n k` is a class
function. -/
lemma isClassFunction_evalGL : IsClassFunction (F.evalGL (n := n)) := by
  intro g x
  -- Multiplication by `x` intertwines `g` with `x * g * x⁻¹`.
  have h_sim : simClassOf g.val.toLin' = simClassOf (x * g * x⁻¹).val.toLin' :=
    simClassOf_eq_of_equiv x.toLin.toLinearEquiv fun v ↦ by simp
  exact congrArg F h_sim.symm

/-! ### First properties and examples of lifts -/

/-! ### The inverse of the constant function, and characters of degree one -/

end CharacterLifts

/-!
## Green's theorem with Galois action for Brauer functions

Let `k'/k` be an extension of finite fields and `θ` a multiplicative character of an algebraically
closed field `K` over `k'`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.LabelCharacters
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalGL_detChar _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Label characters Ξ_c: orthonormality, central idempotents and twisting by χ∘det

Let k be a finite field, and let T be an injective multiplicative character of an algebraically
closed extension K of k. A label of degree r (`New.IsLabel`) is a monic squarefree polynomial c of
degree r with c(0) ≠ 0. The character Ξ_c = `New.labelChar` T c is the product in `New.Hall`
(parabolic induction) of Green's functions τ_P = `New.greenTau` T P over the irreducible factors P
of c. The file shows that the Ξ_c are orthonormal irreducible characters of GL_r(k). It then studies
the elements e_c = `New.labelIdem` n c of ℂ[GL_n(k)] formed from Ξ_c (0 if c is not a label of
degree |n|), and computes the twist of Ξ_c by χ∘det.

## Main definitions and results

* `New.rankPart_labelChar`, `New.rankInner_labelChar`: Ξ_c lives in dimension r, and the Ξ_c are
  orthonormal.
* `New.IsLabel.isIrreducibleChar_labelChar`: Ξ_c is an irreducible character of GL_r(k).
  `New.lift_labelChar_self` says in the form `New.Lift` that Ξ_c is a genuine character, an
  ℕ-combination of characters. It does not record irreducibility.
* `New.labelIdem_orthogonal`: the e_c are orthogonal idempotents.
* `New.hyperplaneSum_mul_labelIdem`: let l be a nonzero vector. Then e_c kills the sum of χ(det h)⁻¹
  h over the invertible h = 1 + u lᵀ, when the element of kˣ naming χ (`New.charName`) is not a root
  of c.
* `New.tupleIdem`, `New.isCentralProj_tupleIdem`, `New.tupleIdem_orthogonal`: the tensor products
  ⊗_w e_{c_w} over a finite family of fields k_w are orthogonal central idempotents.
* `New.evalGL_labelChar_mul_det`: multiplying the character Ξ_c by `χ ∘ det` scales the roots of `c`
  by the unit x_χ of `k` that corresponds to `χ` under `T`.

Notions from other files:
* `New.charName`: For T injective, the group isomorphism χ ↦ x_χ from the multiplicative characters
  of k to k^×, inverse to a ↦ θ_a restricted to k, with θ_a taken for Q = |k|.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsIrreducibleChar`: `f` is an irreducible character, stated as three conditions: (a) `f` is a
  character, (b) `New.classInner f f = 1`, and (c) for every class function `h` and every `y`,
  `f 1 * New.classInner f (h (· * y)) = New.classInner f h * f y`.
* `New.IsFaithfulMulChar`: K is algebraically closed and the character T of Kˣ is injective.
* `New.thetaChar`: The character θ_x = T^a of K, where a is a chosen natural number with
  T(x) = exp(2πi/(Q−1))^a.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` for sources.
-/

namespace New

/-!
## Orthonormality and irreducibility of Green's characters

Most proofs go by induction on the irreducible factors of c. Orthonormality uses `New.Hall.skew`,
which is adjoint to multiplication by τ_P and is a derivation.
-/

/-!
## Label idempotents and hyperplane sums

For a polynomial `c` over `k`, `New.labelIdem n c` is the element
`e_c = ∑ (Ξ_c(1) / |G|) · conj Ξ_c(g) · g` of `ℂ[G]`, `G = GL_n(k)`, where `Ξ_c` is Green's
character with label `c` (`New.labelChar`); it is `0` unless `c` is a label of degree `|n|`.
-/

section LabelIdempotents

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Hall _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.Submodule _root_.MonoidAlgebra _root_.GRHReadable.Representation _root_.Representation

attribute [local instance low] Fintype.ofFinite

variable {n ι : Type _} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {k : Type _}
  [Field k] [Finite k]

/-- Each polynomial c over k gives an element e_c of ℂ[G], where G = GL_n(k). If c is a label of
degree |n| (monic, squarefree, nonzero constant term), e_c = ∑_g (Ξ_c(1)/|G|)·conj Ξ_c(g)·g, with
Green's class function Ξ_c formed with a fixed faithful character. If c is not such a label,
e_c = 0. The family (e_c), indexed by all polynomials c, consists of idempotents, and those of
distinct polynomials have product zero. -/
lemma labelIdem_orthogonal : OrthogonalIdempotents (labelIdem (k := k) n) := by
  classical
  refine OrthogonalIdempotents.iff_mul_eq.mpr fun c d ↦ ?_
  obtain h_not_labels | ⟨hc, hd⟩ := em' (IsLabel (Fintype.card n) c ∧ IsLabel (Fintype.card n) d)
  · -- If `c` or `d` is not a label of degree `|n|`, one factor is `0`.
    aesop (add simp labelIdem)
  ext x
  let Ξ (c : Polynomial k) : GL n k → ℂ := (labelChar (faithfulChar k) c).evalGL
  obtain ⟨hc_isChar, -, -⟩ := hc.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
  -- The convolution identity of the irreducible character `Ξ d` (last clause of
  -- `IsIrreducibleChar`); the inner product of `Ξ d` and `Ξ c` on its right side is `1` or `0` by
  -- `rankInner_labelChar`.
  have h_conv : Ξ d 1 * ((∑ t, starRingEnd ℂ (Ξ d t) * Ξ c (t * x⁻¹)) / Fintype.card (GL n k)) =
      (if d = c then 1 else 0) * Ξ d x⁻¹ := by
    obtain ⟨-, -, h_conv⟩ := hd.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
    simpa only [Ξ, classInner_evalGL, rankInner_labelChar _ hd c hc, finMean,
      finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using h_conv (Ξ c) isClassFunction_evalGL
        x⁻¹
  -- The coefficient at `x` of the product is `Ξ c 1 / |GL n k|` times the left side of `h_conv`.
  suffices h_coeff : Ξ c 1 / Fintype.card (GL n k) * (Ξ d 1 / Fintype.card (GL n k)) *
      ∑ t, Ξ c (t * x⁻¹) * starRingEnd ℂ (Ξ d t) =
        if d = c then Ξ c 1 / Fintype.card (GL n k) * Ξ c x⁻¹ else 0 by
    simpa [hc, hd, apply_ite (coeff · x), eq_comm (a := c),
      ← hc_isChar.apply_inv, mul_mul_mul_comm _ _ (_ / _), ← mul_sum, labelIdem,
      coeff_mul_apply_right, Finsupp.sum_fintype] using h_coeff
  grind

/-- The coefficients of `e_c = New.labelIdem n c` form a class function on `GL_n(k)`: they are
constant on conjugacy classes. -/
lemma isClassFunction_labelIdem_coeff (c : Polynomial k) :
    IsClassFunction (labelIdem n c).coeff := by
  aesop (add simp [labelIdem, isClassFunction_evalGL])

variable {k : ι → Type _} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)]
  (c : ∀ w : ι, Polynomial (k w))

/-- Let `c = (c_w)` be a tuple of polynomials over the finite fields `k w`, and let `tupleIdem n c`
be the tensor product of the label idempotents `e_{c_w}`, an element of the complex group algebra of
`∏_w GL_n(k w)`. This element is a central idempotent (`New.IsCentralProj`): it is idempotent and
its coefficients form a class function on `∏_w GL_n(k w)`. -/
lemma isCentralProj_tupleIdem : IsCentralProj (tupleIdem n c) :=
  .piTensorElem fun w ↦ ⟨labelIdem_orthogonal.idem (c w), isClassFunction_labelIdem_coeff (c w)⟩

/-- For each tuple (c_w) of polynomials over the finite fields k_w, `tupleIdem` is the tensor
product ⊗_w e_{c_w} of the label idempotents of the group algebras of GL_n(k_w). It lies in the
group algebra of ∏_w GL_n(k_w). These elements are idempotents, and those of distinct tuples have
product zero. -/
lemma tupleIdem_orthogonal : OrthogonalIdempotents (tupleIdem (k := k) n) := by
  refine ⟨fun c ↦ (isCentralProj_tupleIdem c).left, fun c d hcd ↦ ?_⟩
  -- Distinct tuples differ at some `w`, where the label idempotents are orthogonal.
  obtain ⟨w, hw⟩ : ∃ w : ι, c w ≠ d w := ne_iff.mp hcd
  exact piTensorElem_mul_eq_zero w (labelIdem_orthogonal.ortho hw)

end LabelIdempotents

/-!
## Twisting by χ∘det and distinct conjugates of powers of a generator

* `New.scaleRootsEquiv`, `New.IsLabel.scaleRoots`: scaling the roots of a label by a unit `a` of `k`
  is multiplicative and preserves labels.
* `New.injOn_Iio_pow_card_pow_of_isPrimitiveRoot`: for `9 ∣ |k| - 1`, a power `ξ ^ l ^ a`, with `l`
  prime, of a primitive `(|k| ^ 3 ^ (e + 1) - 1)`-th root of unity has `3 ^ (e + 1)` distinct
  conjugates over `k`.
* `New.evalGL_labelChar_mul_det`: twisting `Ξ_c` by `χ ∘ det` scales the roots of `c` by the name of
  `χ`.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.PadicLimitsValuation
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation

This file proves three groups of facts. `New.isAlgebraic_of_norm_complexToCp_le` shows that a
complex number that stays ℓ-adically bounded under all isomorphisms ℂ ≅ ℚ̄_ℓ, for one prime ℓ, is
algebraic. The second section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d); the third collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` of norm 1 with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

/-!
## An ℓ-adic criterion for algebraicity of complex numbers

A transcendental number can be sent to any transcendental element of `PadicAlgCl ℓ` by
`New.exists_ringEquiv_extend`, and these elements have unbounded norm.
-/

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open _root_.IsDiscreteValuationRing _root_.Real _root_.ENNReal _root_.NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- For `c ≥ 0`, the inequality v(x) ≤ c means `ℓ ^ (-c) ≤ ‖x‖`, where v = `ellVal`. -/
lemma ellVal_le_iff : ellVal x ≤ c ↔ ℓ ^ (-c.toReal) ≤ ‖x‖ := by
  simpa [ellVal] using ellVal_le_add_iff norm_one.le

/-- The valuation v = `ellVal` is antitone in the norm: if `‖y‖ ≤ ‖x‖`, then v(x) ≤ v(y). -/
lemma ellVal_le_ellVal (h_le : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y := by
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  rw [ellVal, ellVal, ite_eq_right (hy_pos.trans_le h_le).ne', ite_eq_right hy_pos.ne']
  gcongr
  exact mod_cast (Fact.out : ℓ.Prime).one_lt

/-- The normalised valuation v = `ellVal` on ℚ̄_ℓ (v(x) is the positive part of −log_ℓ ‖x‖, and v(0)
= ∞) is subadditive on products: v(xy) ≤ v(x) + v(y). -/
lemma ellVal_mul_le : ellVal (x * y) ≤ ellVal x + ellVal y := by
  -- if a factor is `0`, the right side is `∞`
  obtain hx | hx := eq_or_ne ‖x‖ 0
  · simp [ellVal, hx]
  obtain hy | hy := eq_or_ne ‖y‖ 0
  · simp [ellVal, hy]
  -- for nonzero arguments this is subadditivity of the positive part, applied to logarithms
  rw [ellVal, ellVal, ellVal, norm_mul, ite_eq_right hx, ite_eq_right hy,
    ite_eq_right (mul_ne_zero hx hy), logb_mul hx hy, neg_add]
  exact ofReal_add_le

/-- The normalised valuation of a nonzero natural number `n` in ℚ̄_ℓ is its ℓ-adic valuation. -/
lemma ellVal_natCast {n : ℕ} (hn : n ≠ 0) : ellVal (ℓ := ℓ) n = padicValNat ℓ n := by
  have h_norm : ‖(n : PadicAlgCl ℓ)‖ = ‖(n : ℚ_[ℓ])‖ := mod_cast PadicAlgCl.norm_extends ℓ n
  simp [hn, h_norm, Padic.norm_eq_zpow_neg_valuation, ellVal, logb_pow, Fact.out, NeZero.ne]

end Valuation

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.TaylorWiles
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auxiliary places, base level, integral Hecke algebra and operators at the auxiliary places

Base data `D` consist of a finite set `D.places` of places and a space `D.forms` of forms of a fixed
type at `D.places`. The forms of principal level at finitely many further places make up a
finite-dimensional space with an integral lattice. Functions on the systems of eigenvalues act on
this space, by a scalar on the forms of each system. Those that keep integral forms make up a closed
integral Hecke algebra. At the auxiliary places, translations and the action of `GL_N` over the
residue fields give operators that commute with this algebra.

## Main definitions and results

* `New.Patching.TaylorWilesPlaces`: Frobenius data at places `w j` whose residue fields have
  order ≡ 1 mod m.
* `New.Patching.BaseLevel.formsOfLevel`: the forms of that type and principal level at `L`, with the
  lattice `New.Patching.BaseLevel.ellIntegralForms` of integral forms and the algebra
  `New.Patching.BaseLevel.integralEnd` that keeps it.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the functions whose
  operator keeps integral forms, and their action; `New.Patching.BaseLevel.isClosed_heckeAlgebra`:
  they form a closed set for the product topology on functions from systems to `PadicAlgCl ℓ`.
* `New.Patching.BaseLevel.localOperators`: the operators that come from translations at one place
  `w j`. They commute with the Hecke algebra.
* `New.Patching.BaseLevel.residueRep`: the action of the groups `GL_N` over the residue fields,
  `N = |n|`; its fixed forms are those of base level
  (`New.Patching.BaseLevel.mem_formsOfLevel_empty_iff_residueRep_fixed`).
* `New.Patching.BaseLevel.exists_higman_operator`: for a finite group `Δ` embedded in the product of
  the groups `GL_N` over the residue fields at the places `w j` (all off level), an operator `Ψ`
  with `∑ g⁻¹ Ψ g = c`.

Notions from other files:
* `New.levelOf`: The elements of K₀ = `stdLevel E n` whose reductions modulo the places w_i lie in a
  subgroup H of ∏_i GL_n(k_{w_i}); for H = ⊥ this is the principal level at these places.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`.
* `New.Patching.Isotypic`: An isotypic space of forms: for a system t of Hecke eigenvalues at the
  finite places, the forms that are Hecke eigenforms with eigenvalues t at almost all places.
* `New.Patching.localFormRep`: The action of GL_N(E_w), N = |n|, on forms at a split place w.

## Relation to the literature

Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers. Here
the setting is integral forms of principal level on a definite unitary group, with any finite
subgroup of the product of the finite general linear groups at the auxiliary places. Freeness holds
only up to a fixed integer and is expressed as one Higman operator. Source: Taylor–Wiles, Ann. Math.
141 (1995); Clozel–Harris–Taylor, Publ. IHES 108 (2008), §3.
-/

noncomputable section

/-!
## Auxiliary places, base level and integral forms

* `New.Patching.TaylorWilesPlaces`, `New.Patching.BaseLevel`: the auxiliary places and the base
  data.
* `New.Patching.BaseLevel.ellIntegralForms`, `New.Patching.BaseLevel.formsOfLevel`,
  `New.Patching.BaseLevel.integralEnd`: the integral forms, the forms of level `L`, and the
  endomorphisms of the latter that keep integral forms.
* `New.Patching.BaseLevel.Eigensystem`, `New.Patching.BaseLevel.IsOffLevel`: the systems of
  eigenvalues that occur, and the places at which all of them have their eigenvalues.
-/

namespace New.Patching

open _root_.GRHReadable.New.Gf _root_.NumberField _root_.Module _root_.Algebra _root_.NormedField

variable {ℓ : ℕ} (E J : Type)
  {n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (V : Space E n 1) (κ : Weight E) (m : ℕ)

variable {E J}

/-! ### The base level and deeper levels -/

variable {V κ m} {D : BaseLevel V κ m} (L : J → FinPlace E)

namespace BaseLevel

/-- The forms of the base level, with no auxiliary places, are forms of every level `L`. -/
lemma formsOfLevel_base_le : D.formsOfLevel ![] ≤ D.formsOfLevel L := by
  -- The principal level at the places `L` lies in the level of the empty family of places.
  have h_le : (levelOf L ⊥ : Subgroup (Gf E n)) ≤ levelOf (![] : Fin 0 → FinPlace E) ⊥ :=
    -- The product of the groups over the empty family is trivial.
    fun g hg ↦ mem_levelOf.mpr
      ⟨levelOf_le_stdLevel hg, Subgroup.mem_bot.mpr (Subsingleton.elim _ _)⟩
  exact inf_le_inf_left D.forms (levelSpace_anti h_le)

end BaseLevel

end New.Patching

/-!
## Scalar action of systems and the integral Hecke algebra

For base data `D` (`New.Patching.BaseLevel`) and finitely many places `L`,
`New.Patching.BaseLevel.formsOfLevel` is the space of forms in `V.forms κ` with two properties. At
`D.places` they satisfy the level condition of `D`. Off `D.places` and its conjugates they have
principal level at `L` and maximal level elsewhere.

* The space has finite dimension and is spanned by its isotypic parts
  (`New.Patching.BaseLevel.formsOfLevel_le_of_eigensystem`), so operators can be compared there
  (`New.Patching.BaseLevel.formEnd_ext`).
* The space has only finitely many systems, and almost every place is off the level
  (`New.Patching.BaseLevel.eventually_isOffLevel`).
* `New.Patching.BaseLevel.diagOp`, `New.Patching.BaseLevel.systemAction`: a function `t` from
  systems to `PadicAlgCl ℓ` acts on the part `x` by the scalar `ιℓ.symm (t x)`.
-/

/-!
## Operators at the auxiliary places

Fix base data `D : New.Patching.BaseLevel` (a type of forms at a finite set of places, a multiple
`c` of the orders of all stabilisers) and auxiliary split places `w j` given by
`Q : New.Patching.TaylorWilesPlaces`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesBounds
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety.IsAbsIntegrallyClosed end GRHReadable.New.Variety.IsAbsIntegrallyClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of exponentials, logarithms and roots of power series

The file first shows that, over an algebraically closed valued field, there is an integral point at
which finitely many given polynomials are at least as large as all their coefficients. It then
bounds the coefficients of power series built by exponentials, logarithms and roots over `ℂ_[p]`.
There `v` denotes the additive valuation with `v(p) = 1`, so that `‖c‖ = p ^ (-v(c))`, and `v(g)`
for a series `g` is the infimum of the valuations of its coefficients. `expSubst g` is `exp ℂ_[p]`
substituted at `g`, written `exp g`, and `logOf f` is `log ℂ_[p]`, the series of `log (1 + X)`,
substituted at `f - 1`, written `log f`. For `g(0) = 0` it proves that `exp g` is integral when
`v(g) ≥ 1 / (p - 1)`, gives a divisibility criterion for `exp g - 1`, and shows that `exp g` lies in
a ring `𝒪[[T]]` if its `m`-th power does, for `m` prime to `p`.

The imported notions used in the statements are these.

* `seriesToCp` is the inclusion of the series with integral coefficients into all series over
  `ℂ_[p]`. Its range consists of the series whose coefficients have norm at most `1`.
* `IsSeriesGenerator B T` says that `T = X + ⋯` and that `B` is the ring of all integral series in
  `T`, written `B = 𝒪[[T]]`.

## Main definitions and results

* `New.exists_val_coeff_le_val_eval`: at one integral point, finitely many polynomials are at least
  as large as all their coefficients.
* `New.norm_coeff_expSubst_le_one`: `exp g` is integral if `g(0) = 0` and `v(g) ≥ 1 / (p - 1)`,
  degree by degree.
* `New.norm_coeff_expSubst_sub_one_le`, `New.IsSeriesGenerator.mem_of_expSubst_smul_eq`: for
  `v(c) ≥ 1 / (p - 1)` and `g(0) = 0`, the number `c` divides `exp g - 1` if it divides `g`, and,
  for `c ≠ 0` and in a ring `𝒪[[T]]`, `c` divides `g` if it divides `exp g - 1`.
* `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`: if `g(0) = 0` and `(exp g) ^ m ∈ 𝒪[[T]]` with `m`
  prime to `p`, then `exp g ∈ 𝒪[[T]]`.

## Relation to the literature

Known result: the Gauss norm equals the supremum norm on the unit polydisc over an algebraically
closed valued field. Source: Bosch, Güntzer and Remmert, *Non-Archimedean Analysis*.

Known result: the integrality of the `p`-adic exponential and logarithm on series of large enough
valuation, and of the binomial series with exponent in `ℤ_p`.
-/

/-!
## A general integral point

Each polynomial is a constant times a polynomial with nonzero reduction. As the residue field is
infinite, there is a point at which none of the reductions vanishes.
-/

section IntegralityPrinciple

open _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.MvPolynomial _root_.GRHReadable.New.Variety.IsAbsIntegrallyClosed

/-- Over an algebraically closed valued field there is an integral point at which each of finitely
many polynomials takes a value at least as large as all its coefficients. -/
lemma New.exists_val_coeff_le_val_eval {K σ : Type*} {n : ℕ} [Field K] [IsAlgClosed K]
    (v : Valuation K NNReal) (f : Fin n → MvPolynomial σ K) :
    ∃ y : σ → v.valuationSubring,
      ∀ (i : Fin n) (m : σ →₀ ℕ),
        v ((f i).coeff m) ≤ v (eval (algebraMap v.valuationSubring K ∘ y) (f i)) := by
  classical
  -- Write `f i = c i • g i` with `g i` over `V` of nonzero reduction. The residue field is
  -- algebraically closed, hence infinite, so at some `y` no reduction vanishes: each `g i` takes
  -- a unit value at `y`.
  set V : ValuationSubring K := v.valuationSubring
  have h_scale (q : MvPolynomial σ K) :
      ∃ (c : K) (g : MvPolynomial σ V), map (residue V) g ≠ 0 ∧ q = c • g.map (algebraMap V K) := by
    -- A coefficient `q.coeff k` of largest valuation divides the others, with quotients `w m`.
    obtain ⟨k, hk⟩ : ∃ k : σ →₀ ℕ, ∀ m ∈ q.support,
        V.valuation (q.coeff m) ≤ V.valuation (q.coeff k) :=
      Set.exists_upper_bound_image q.support (V.valuation ∘ q.coeff) (Set.toFinite _)
    have h_dvd : ∀ m ∈ q.support, ∃ w : V, (w : K) * q.coeff k = q.coeff m :=
      fun m hm ↦ (V.valuation_le_iff _ _).1 (hk m hm)
    choose! w hw using h_dvd
    let g : MvPolynomial σ V := monomial k 1 + ∑ d ∈ q.support.erase k, monomial d (w d)
    have h_coeff (d : σ →₀ ℕ) :
        g.coeff d = if k = d then 1 else if d ∈ q.support then w d else 0 := by
      obtain rfl | hkd := eq_or_ne k d <;> simp [g, coeff_monomial, coeff_sum, eq_comm, *]
    refine ⟨q.coeff k, g, ne_of_apply_ne (·.coeff k) (by simp [coeff_map, h_coeff]), ?_⟩
    ext d
    rw [coeff_smul, coeff_map, h_coeff]
    split_ifs with hkd hd
    · simp [hkd]
    · simp [← hw d hd, mul_comm]
    · simpa using hd
  -- Now `f i = c i • g i`, and the reduction of each `g i` is not zero.
  choose c g hg hfg using fun i : Fin n ↦ h_scale (f i)
  have : IsAlgClosed (ResidueField V) :=
    ((of_isIntegrallyClosedIn K).of_surjective residue_surjective).isAlgClosed
  -- Over an infinite field a nonzero polynomial has a nonzero value.
  obtain ⟨y₀, hy₀⟩ :
      ∃ y₀ : σ → ResidueField V, eval y₀ (∏ i : Fin n, map (residue V) (g i)) ≠ eval y₀ 0 :=
    not_forall.1 fun h_eq ↦ prod_ne_zero_iff.2 (fun i _ ↦ hg i) (MvPolynomial.funext h_eq)
  obtain ⟨y, rfl⟩ : ∃ y : σ → V, residue V ∘ y = y₀ := residue_surjective.comp_left y₀
  have h_unit (i : Fin n) : IsUnit (eval y (g i)) := by
    rw [map_prod, map_zero, prod_ne_zero_iff] at hy₀
    rw [← residue_ne_zero_iff_isUnit]
    simpa [eval_map, ← eval₂_comp] using hy₀ i (mem_univ i)
  refine ⟨y, fun i m ↦ ?_⟩
  -- The factor `c i` is common, and the unit `eval y (g i)` divides every coefficient of `g i`.
  have h_le : v (algebraMap V K ((g i).coeff m)) ≤ v (algebraMap V K (eval y (g i))) :=
    (Valuation.integer.integers v).le_of_dvd (h_unit i).dvd
  grw [hfg i, coeff_smul, coeff_map, smul_eval, eval_map, ← eval₂_comp, smul_eq_mul, map_mul,
    map_mul, h_le]

end IntegralityPrinciple

/-!
## Bounds for exponentials, logarithms and roots

The bounds come from Legendre's formula for `v(j!)` and from the binomial series over `ℤ_p`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.AuxiliaryPair
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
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

variable (E r n : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  [WeilData E]

/-! ### Descent pairs and their forms on V -/

namespace DescentPair

variable {E r n} (O : DescentPair E r n)

/-! ### The theta kernel and the normalized descent -/

/-! ### Hecke polynomials -/

omit [WeilData E] in
/-- Let w be split with w, w̄ off M and Q. If a form y on V, viewed as a function on the finite
points, is spherical at w and the Hecke polynomial at each T acts on it by p(T)
(`New.HasHeckePolynomial`), then `New.DescentPair.heckePolyOnForms` at X sends y to p(X) • y. -/
lemma heckePolyOnForms_eq_smul {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) {y : O.FormV} {p : ℂ → ℂ}
    (hy : HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw p
      y.val.val) (X : ℂ) :
    O.heckePolyOnForms hw hS X y = p X • y := by
  obtain ⟨-, h_eigen⟩ := hy
  -- The inclusion of algebraic forms commutes with the Hecke operators.
  have h_incl : (heckePolyOp (algFormRep O.columnCount O.detExp) hw X y.val).val =
      heckePolyOp (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw X y.val.val :=
    map_heckePolyOp (Submodule.subtype _) X fun _ _ ↦ rfl
  exact Subtype.ext (Subtype.ext (h_incl.trans (h_eigen X)))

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

/-!
## Residue rings and level indices for the modulus of level places

`X.levelModulus 1` is the product of the places of `X : New.LevelPlaces E`; we consider its quotient
ring.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.TestedForms
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Point forms, Hecke adjoints and false lifts on the definite space of a descent pair

This file studies algebraic forms on the definite space `V = I_n` of a descent pair `O`
(`New.DescentPair`). The pair gives a space `W` of rank `r`, an embedding `O.incl` of `r` into `n`,
and places indexed by `O.ChosenIndex` (the set M of chosen places) and `O.TwistIndex` (the set Q of
the twist). For each `σ ∈ Aut ℂ`, `New.LevelPlaces.LevelForm.innerAt σ` is `σ⁻¹` of the inner
product of the `σ`-conjugates of two forms. Point forms, supported on one class, have explicit inner
products and descents, and the Hecke polynomial `H_w(X)` at a split place has an explicit adjoint
for these pairings. Let `Z` (in use, the space of lifts) lie in the image of a central idempotent
`e₀` and be killed by `H_w(X_*)`, where `X_* = O.liftHeckeRoot w`. On forms orthogonal to the false
lifts, the orthogonal projection (for `σ = 1`) to `Z` does not increase the norm at any `σ`.

## Main definitions and results

* `New.Rows.IsPointLift`, `New.Rows.exists_isPointLift`, `New.Rows.pointLift`: an element `A` of the
  integral level with prescribed columns at `O.ChosenIndex` and rows at `O.TwistIndex`.
* `New.Rows.pointForm`: the point form at `h A`; `New.Rows.inner_pointForm` and
  `New.Rows.normalizedDescent_pointForm` compute its inner products and its descent
  `New.DescentPair.normalizedDescent`, whose finite datum is `New.Rows.pointFormDatum`.
* `New.LevelPlaces.LevelForm.innerAt_heckePolyOnForms` computes the adjoint of `H_w(X)` for the
  pairing `innerAt σ`.
* `New.DescentPair.falseLiftsAt`, `New.DescentPair.IsOrthogonalToFalseLifts`,
  `New.DescentPair.IsTestForm`: false lifts, the forms orthogonal to them, and the integral ones
  among these for a fixed `e₀` and `Z = ker O.normalizedDescent`.
* `New.Selmer.DenominatorLe`: a bound on the ℓ-adic denominator of the projection to a subspace Z.
* `New.DescentPair.normSqAt_starProjection_le`: on forms orthogonal to the false lifts the
  projection to Z does not increase the norm at σ.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of the index set r into the larger index set n, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on V = I_n with the weight, level and character of
  the pair; the level sits at two finite sets of split places, M and Q.
* `New.DescentPair.heckePolyOnForms`: the operator H_w(X) = ∑_i (−X)^i q^{i(i−1)/2} T_{w,i} on
  forms, for a split place w that, with its conjugate, is off M and Q;
  `New.DescentPair.liftHeckeRoot` w is the value X_* at which it is taken.
* `New.DescentPair.normalizedDescent`: the descent, a linear map from forms Ξ on V to functions on
  U(W)(𝔸): its value at g is the class sum over h, for `New.DescentPair.levelGroup`, of
  `New.DescentPair.conjKernel` at g and h applied to Ξ(h). It is adjoint to the lift from W
  (`New.DescentPair.inner_thetaLift`).
* `New.LevelPlaces.placeAt`: the chosen places and the places of Q as one family, indexed by
  `O.ChosenIndex ⊕ O.TwistIndex`.

## Relation to the literature

See `New.OneLift.ComparisonOperator.GluingMaps` and `New.OneLift.LiftVolumeHeight` for related
work.
-/

/-!
## Point forms with prescribed finite datum: inner products and descent

Moving the point by an element `A` of the integral level changes the block datum `Ψ(T)` of the
descent to `Ψ(A⁻¹ T)`.
-/

/-! ## The adjoint of the Hecke polynomial at a split place -/

namespace New

/-- The σ-conjugate pairing `New.LevelPlaces.LevelForm.innerAt σ` on forms on V is the restriction
of a pairing `B` of all smooth forms of the same weight, semilinear for σ⁻¹ ∘ conj ∘ σ in the first
variable, that is invariant under right translation `New.Space.formTranslation`. -/
lemma DescentPair.exists_invariant_pairing_eq_innerAt {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair E r n)
    (σ : ℂ ≃+* ℂ) :
    ∃ B : (stdSpace E n).forms (O.columnCount, O.detExp)
        →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))]
        (stdSpace E n).forms (O.columnCount, O.detExp) →ₗ[ℂ] ℂ,
      (∀ φ φ' : O.FormV, φ.innerAt σ φ' = B φ.toSmoothForm φ'.toSmoothForm) ∧
      ∀ (g : Gf E n) (x y : (stdSpace E n).forms (O.columnCount, O.detExp)),
        B ((stdSpace E n).formTranslation (O.columnCount, O.detExp) g x)
          ((stdSpace E n).formTranslation (O.columnCount, O.detExp) g y) = B x y := by
  -- By definition `innerAt σ` is the restriction of `smoothPairing` for the Gram form `G`, times
  -- the index of the level.
  let G : (WeylIndex n O.columnCount → ℂ)
    →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))]
      (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ :=
    Matrix.toLinearMapₛₗ₂' ℂ _ (RingHom.id ℂ) weylGramOver
  have hG (γ : U (stdSpace E n).J) (u v : WeylIndex n O.columnCount → ℂ) :
      G ((stdSpace E n).weightRep O.columnCount O.detExp γ u)
        ((stdSpace E n).weightRep O.columnCount O.detExp γ v) =
        G u v := by
    -- After applying `σ` this is the invariance of `gramForm` on `σ`-conjugates.
    apply σ.injective
    simpa [G, Int.cast_comm, Matrix.toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum] using gramForm_map_weightRep σ γ u v
  refine ⟨(stdLevelIndex O.levelGroup : ℂ) • smoothPairing (κ := (O.columnCount, O.detExp)) G hG,
    fun φ φ' ↦ ?_, fun g x y ↦ by simp only [LinearMap.smul_apply, smoothPairing_formTranslation]⟩
  unfold LevelPlaces.LevelForm.innerAt
  rfl

/-- Let w ≠ w̄ be a finite place such that w and w̄ are off the level, that is, outside the places
of M and Q and their conjugates. The operator H_w(X) = `O.heckePolyOnForms` on forms on V is the
polynomial ∑ (−X)^i q^{i(i−1)/2} T_{w,i} in the Hecke operators at w, q the norm of w. Its adjoint
for the σ-conjugate pairing `New.LevelPlaces.LevelForm.innerAt` is H_{w̄}(X'), with
X' = σ⁻¹(conj(σX)). -/
lemma LevelPlaces.LevelForm.innerAt_heckePolyOnForms {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (σ : ℂ ≃+* ℂ) (φ φ' : O.FormV) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (hw_star_off : star w ∉ O.places.conjClosure) (X : ℂ) :
    innerAt σ (O.heckePolyOnForms hw hw_off X φ) φ' =
      innerAt σ φ
        (O.heckePolyOnForms (star_injective.ne hw) hw_star_off (σ.symm (star (σ X))) φ') := by
  obtain ⟨B, hB_eq, hB_inv⟩ := O.exists_invariant_pairing_eq_innerAt σ
  rw [hB_eq, hB_eq]
  exact heckePolyOp_adjoint hw B (mem_sphericalAt φ hw_off) (mem_sphericalAt φ' hw_off) hB_inv X

/-!
## False lifts, denominators of lifts and the norm bound for projections

Orthogonal complements and projections refer to the inner product `innerAt 1`.
-/

namespace DescentPair

open _root_.LinearMap _root_.Complex _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.LinearMap.IsSymmetric _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- The place `PadicPlace.ofIso ι` is `ι` followed by `ℚ̄_ℓ ⊆ ℂ_ℓ`. -/
lemma _root_.GRHReadable.New.PadicPlace.ιₚ_ofIso {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (z : ℂ) :
    (PadicPlace.ofIso ι).ιₚ z = algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (ι z) :=
  rfl

omit [WeilData E] [DecidableEq n] in
/-- For g in ∏_{w ∈ M} GL_r(k_w), the number ∏_w χ_w(det g_w) is a root of unity, where
χ_w = `O.tamePart w` is the tame part at w of the character μ of `O`, a character of the residue
field k_w. -/
lemma isOfFinOrder_prod_tamePart_det (g : O.ChosenGL r) :
    IsOfFinOrder (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) :=
  (CommMonoid.torsion ℂ).prod_mem fun i _ ↦
    isOfFinOrder (O.tamePart (O.chosenPlace i)).toMonoidHom (g i).det.isUnit.isOfFinOrder

/-- Let M = `O.ChosenIndex` be the set of chosen places w of the pair, with residue fields k_w, and
ψ_w = `O.tamePart w` the tame part at w of the character μ of `O`, a character of k_w. In the
action `O.formAction` of ∏_{w ∈ M} GL_r(k_w) on forms on V, an element g acts as ∏_w ψ_w(det g_w)
times right translation by an integral element that reduces at each w in M to the matrix equal to
g_w on the indices `O.incl` and to 1 on the others, and to 1 at the places of Q. For every
automorphism σ of ℂ this action preserves the σ-conjugate pairing: ⟨gx, gy⟩_σ = ⟨x, y⟩_σ. -/
lemma innerAt_formAction (σ : ℂ ≃+* ℂ) (g : O.ChosenGL r) (x y : O.FormV) :
    innerAt σ (O.formAction g x) (O.formAction g y) = innerAt σ x y := by
  -- `O.formAction g` is a translation `T` times a root of unity `c`.
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det
  let T : End ℂ ((stdSpace E n).forms (O.columnCount, O.detExp)) :=
    (stdSpace E n).formTranslation (O.columnCount, O.detExp)
      (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))
  have h_act (z : O.FormV) : (O.formAction g z).toSmoothForm = c • T z.toSmoothForm := rfl
  have h_norm : ‖σ c‖ = 1 :=
    (isOfFinOrder σ.toMonoidHom (O.isOfFinOrder_prod_tamePart_det g)).norm_eq_one
  have h_unit : σ.symm (star (σ c)) * c = 1 := by
    apply σ.injective
    simp [conj_mul', h_norm]
  obtain ⟨B, hB_eq, hB_inv⟩ := O.exists_invariant_pairing_eq_innerAt σ
  calc innerAt σ (O.formAction g x) (O.formAction g y)
      = (σ.symm (star (σ c)) * c) • B (T x.toSmoothForm) (T y.toSmoothForm) := by
        rw [hB_eq, h_act, h_act, map_smulₛₗ₂, LinearMap.map_smul, smul_smul]
        rfl
    _ = innerAt σ x y := by rw [h_unit, one_smul, hB_inv, hB_eq]

omit [WeilData E] in
/-- An operator f on forms on V that commutes with the action `New.DescentPair.formAction` of
∏_{w ∈ M} GL_r(k_w) preserves the image of every element e₀ of the group algebra. -/
lemma range_groupAlgAction_mem_invtSubmodule {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {f : End ℂ O.FormV} (h_comm : ∀ g : O.ChosenGL r, Commute f (O.formAction g)) :
    (O.groupAlgAction e₀).range ∈ End.invtSubmodule f := by
  have : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  rintro _ ⟨y, rfl⟩
  have h_apply (g : O.ChosenGL r) : f (O.formAction g y) = O.formAction g (f y) :=
    LinearMap.congr_fun (h_comm g).eq y
  -- `O.groupAlgAction e₀` is a linear combination of the `O.formAction g`.
  have h_alg : O.groupAlgAction e₀ (f y) = f (O.groupAlgAction e₀ y) := by
    simp [asAlgebraHom_eq_sum, h_apply]
  exact ⟨f y, h_alg⟩

omit [WeilData E] in
/-- The Hecke polynomial operators `New.DescentPair.heckePolyOnForms` at two split places w and u
off the level commute: H_w(X) H_u(Y) y = H_u(Y) H_w(X) y for all complex X, Y and all forms y on V.
The places may be equal or conjugate. -/
lemma heckePolyOnForms_comm {w : FinPlace E} (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure)
    {u : FinPlace E} (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (X Y : ℂ) (y : O.FormV) :
    O.heckePolyOnForms hw hw_off X (O.heckePolyOnForms hu hu_off Y y) =
      O.heckePolyOnForms hu hu_off Y (O.heckePolyOnForms hw hw_off X y) := by
  -- Both sides are double sums of products of Hecke operators at `w` and `u`, which commute on
  -- `y` since it is spherical at both places.
  let π : Representation ℂ (Gf E n)
      (SmoothForm (stdSpace E n).embFin ((stdSpace E n).weightRep O.columnCount O.detExp)) :=
    algFormRep O.columnCount O.detExp
  have h_comm (i j : ℕ) :
      heckeSplit π hw i (heckeSplit π hu j y.val) = heckeSplit π hu j (heckeSplit π hw i y.val) :=
    heckeSplit_comm hw hu i j (y.mem_sphericalAt hw_off) (y.mem_sphericalAt hu_off)
  apply Subtype.ext
  change heckePolyOp π hw X (heckePolyOp π hu Y y.val) =
    heckePolyOp π hu Y (heckePolyOp π hw X y.val)
  simpa [heckePolyOp, heckePolyEval, Finset.smul_sum, smul_smul, h_comm, mul_comm] using
    Finset.sum_comm

/-- A central idempotent e₀ of the group algebra of ∏_{w ∈ M} GL_r(k_w) acts on forms on V
self-adjointly for the pairing `innerAt σ`, for every σ: ⟨e₀x, y⟩_σ = ⟨x, e₀y⟩_σ. -/
lemma innerAt_groupAlgAction {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e₀)
    (σ : ℂ ≃+* ℂ) (x y : O.FormV) :
    innerAt σ (O.groupAlgAction e₀ x) y = innerAt σ x (O.groupAlgAction e₀ y) := by
  have : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  exact he.self_adjoint O.formAction σ (innerAt σ) (O.innerAt_formAction σ) x y

end DescentPair

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.SelmerHypotheses
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bad places, ℓ-adic avatars and hypotheses on conjugate self-dual representations

Fix data `D`, a prime `ℓ` and a descent pair `O` (`New.DescentPair`) with chosen places
`O.chosenPlace`. This file introduces the bad places and the `ℓ`-adic avatars of characters of
`U(1)`. It states the hypotheses on conjugate self-dual `ℓ`-adic representations `R` of the
absolute Galois group of the CM field `D.E` under which Selmer groups are bounded: conjugate
self-dual representations of given level, main summands and representations of a type. It also
defines lift settings and the idempotents of tuples of types acting on forms. The two primes
`p₀`, `p₁` of the data are `D.levelPrime 0` and `D.levelPrime 1`.

## Main definitions and results

* `New.Selmer.IsConjSelfDual`: `R` is continuous, has a non-degenerate trace form on the span of its
  image, and is conjugate self-dual up to a twist.
* `New.Selmer.IsConjSelfDualOfLevel`: moreover `R` has given jumps and is of finite type at the
  places off a set `S` and at those above `ℓ p₀ p₁`, and has good reduction at those of them prime
  to `p₀ p₁`.
* `New.Selmer.IsMainSummandLike`: the case `S = ∅`, with conditions on the jumps, the ramification
  above `p₀ p₁` and the size of the image.
* `New.Selmer.IsLiftSetting`, `New.Selmer.typeProjection`: descent pairs with type polynomials
  suited to a twist, and the idempotents of tuples of types acting on forms.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of its r indices into a set of n > r indices, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on the definite space `V = I_n` with the weight and
  level of `O`; the product of the groups `GL_r(k_w)` at the chosen places acts on them.
* `New.conjGal`: The map `g ↦ g^c = c g c`, with `c` complex conjugation.

## Relation to the literature

See `Lib.ClassField.Avatar.LocalGlobalCompatibility` for sources.
-/

noncomputable section

/-!
## Bad places and ℓ-adic avatars of characters of U(1)

For the data `D`, an embedding of `D.E` in `ℚ̄` (`New.Ω`) is fixed.

* `New.Selmer.avatar_conjGal_mul_avatar`: `μ(g^c) μ(g) = cyc(g)^{2j - k}`.
-/

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

namespace New.Selmer

/-!
## Hypotheses on conjugate self-dual representations for Selmer bounds

* `New.Selmer.twistError`: the number `e'_ℓ` of the twisting theorem.

`New.CoeffRing ℓ` are the rings of integers of finite Galois extensions of `ℚ_ℓ`, and
`∀ᶠ O in .atTop` means for all large ones; `New.ellVal` and `New.CoeffRing.normLength` are
normalised so that `ℓ` counts one.
-/

section RowColumnDefs

open _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Set _root_.Set

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ]
  {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E n)

omit [PadicIso ℓ] in
/-- A bound for the Selmer group with divisible coefficients comes with a twisted lattice. -/
lemma HasDivisibleSelmerLengthLe.hasTwistedLattice {n : Type} [Fintype n] [DecidableEq n]
    {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E n} {Q : Finset (FinPlace D.E)} {γ : AbsGal D}
    {ζ : intQpBar ℓ} {sel : ENNReal} (h : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel) :
    HasTwistedLattice ψ R γ ζ :=
  Filter.Eventually.mono h fun _ ⟨u, ψ', ζ', h_lattice, _⟩ ↦ ⟨u, ψ', ζ', h_lattice⟩

omit [PadicIso ℓ] in
/-- A bound for the Selmer group with divisible coefficients holds for every larger bound. -/
lemma HasDivisibleSelmerLengthLe.mono {n : Type} [Fintype n] [DecidableEq n]
    {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E n} {Q : Finset (FinPlace D.E)} {γ : AbsGal D}
    {ζ : intQpBar ℓ} {sel sel' : ENNReal} (h : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel)
    (h_le : sel ≤ sel') : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel' :=
  Filter.Eventually.mono h fun _ ⟨u, ψ', ζ', h_lattice, h_len⟩ ↦
    ⟨u, ψ', ζ', h_lattice, h_len.trans h_le⟩

end RowColumnDefs

/-!
## The normalising character, lift settings, main summands and representations of a type

Conventions: a label is a polynomial over the residue field at a place of `O.chosenPlace`.

* `New.Selmer.normalizingAvatar`, `New.Selmer.normalizingAvatar_eq_of_isFrob_inv`,
  `New.Selmer.normalisedRep`: the normalising character, its Frobenius values, and the twist of a
  representation by it.
-/

/-!
## Lift settings, label idempotents, and split places off the level

Small facts used with a descent pair `O` (`New.DescentPair`) and a tuple `c` of polynomials over the
residue fields at the places `O.chosenPlace i`. Only `New.Selmer.IsLiftSetting.card_le` and
`New.Selmer.IsLiftSetting.isChosen_chosenPlace` assume that the tuple is a lift setting for a twist
(`New.Selmer.IsLiftSetting`). The other facts hold for any tuple `c`.

* `New.Selmer.IsLiftSetting.isSymmetric_typeProjection`,
  `New.Selmer.IsLiftSetting.typeProjection_eq_self_of_mem_range`,
  `New.Selmer.IsLiftSetting.range_typeProjection_mem_invtSubmodule`: the idempotent
  `typeProjection O c` is self-adjoint and fixes its range. Its range is stable under the Hecke
  polynomials `O.heckePolyOnForms` off the level.
-/

section AptTuples

open _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Gf _root_.Module.End _root_.LinearMap

variable {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section Labels

variable {O : DescentPair D.E r n}
  {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} {ϑ : D.Twist}

/-- If the labels `c` form a lift setting for the twist `ϑ` (`New.Selmer.IsLiftSetting`), the
dimension `card n` of the space `V` of the descent pair is at most twice the rank
`D.n D.m = D.k + D.m * (D.t + 1)`. -/
lemma IsLiftSetting.card_le (hc : IsLiftSetting O c ϑ) : card n ≤ 2 * D.n D.m := by
  -- `card n ≤ D.r + D.t` with `D.t = 5 * D.r`, while `D.n D.m ≥ D.m * D.t ≥ 10000 * D.t`.
  have h_card : card n ≤ D.r + D.t := by grind [hc.rank_le]
  grind [Data.n, mul_le_mul_left D.ten_thousand_le_m D.t]

open scoped _root_.Classical in
/-- The idempotent `typeProjection O c`, by which the tuple of labels `c` acts on the forms on the
space `V` of the descent pair `O`, is self-adjoint. -/
lemma IsLiftSetting.isSymmetric_typeProjection [DecidableEq n] : (typeProjection O c).IsSymmetric :=
  O.innerAt_groupAlgAction (isCentralProj_tupleIdem c) _

open scoped _root_.Classical in
/-- The idempotent `typeProjection O c` fixes every form `y` in its range. -/
lemma IsLiftSetting.typeProjection_eq_self_of_mem_range [DecidableEq n] {y : O.FormV}
    (hy : y ∈ (typeProjection O c).range) : typeProjection O c y = y :=
  (LinearMap.IsIdempotentElem.mem_range_iff ((isCentralProj_tupleIdem c).1.map _)).1 hy

end Labels

/-- Let `c` be a tuple of polynomials over the residue fields at the chosen places of the descent
pair `O`, and `typeProjection O c` the idempotent by which the tensor product of their label
idempotents (`New.tupleIdem`) acts on the forms on `V`. Let `w` be a split place such that neither
`w` nor its conjugate is among the places of `O`. For every complex number `x`, the range of
`typeProjection O c` is stable under the Hecke polynomial at `w` evaluated at `x`, the operator
`∑_{i ≤ card n} (-x) ^ i q ^ (i (i - 1) / 2) T_{w,i}`, with `q` the norm of `w` and `T_{w,i}` the
Hecke operators at `w`. -/
lemma IsLiftSetting.range_typeProjection_mem_invtSubmodule {O : DescentPair D.E r n}
    {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} [DecidableEq n]
    {w : FinPlace D.E} (hw : star w ≠ w) (hw_places : w ∉ O.places.conjClosure) (x : ℂ) :
    (typeProjection O c).range ∈ (O.heckePolyOnForms hw hw_places x).invtSubmodule := by
  -- It suffices that the action of each group element `g` on forms commutes with the Hecke
  -- polynomial. Up to a scalar it is translation by an element that is trivial at `w` and `star w`;
  -- this commutes with the translations by elements `u` supported there, which is enough by
  -- `map_heckePolyOp`.
  refine O.range_groupAlgAction_mem_invtSubmodule fun g ↦ LinearMap.ext fun y ↦ Subtype.ext ?_
  have h_off : ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) ∈ trivialOn n {w} := by
    grind [liftResidue, mem_trivialOn, mem_supportedOn]
  have h_comm (u : Gf D.E n) (hu : u ∈ supportedOn n {w}) :
      Commute u ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) :=
    commute_supportedOn_trivialOn hu h_off
  -- The action of `g` is a scalar multiple of this translation, so both pass through the operator.
  refine (map_smul ..).trans (congrArg _ (map_heckePolyOp (algFormRep _ _ _) x fun u hu ↦ ?_).symm)
  rw [← mul_apply, ← (h_comm u hu).map, mul_apply]

end AptTuples

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.HeckeStrings
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chains of roots for weak lifts, and Hecke-stable subspaces of forms

Let `O` be a descent pair, with spaces W and V of ranks r < n, put t = n − r, and let `f` be a
nonzero eigenform on V with Galois representation R. Its normalised representation is u = R ⊗ χ. The
case of interest is that det (1 − u(g)) = 0 for all g, the condition that defines weak lifts.

Notions from other files:
* `New.Parameters`, `New.Data`: the fixed parameters P and admissible data D over them (numerical
  scales, ranks, levels); D determines the CM field E = `D.E`.
* `New.DescentPair`: places, weights and a hermitian space W of rank r, beside the definite space
  V = `New.stdSpace` of rank n > r; `New.DescentPair.rankDiff` is t = n − r. The forms on V have
  the weight (`columnCount`, `detExp`): column numbers and a power of the determinant at each
  infinite place.
* `New.Patching.Isotypic`: spaces of forms with given Hecke eigenvalues at almost all places; such a
  space `x` has Hecke polynomials `x.heckePolyAt w` and a Galois representation `x.galRep`.
* `New.Selmer.normalisedRep`: the twist of a Galois representation by the ℓ-adic character
  χ = `New.Selmer.normalizingAvatar`, the avatar of an algebraic Hecke character made from W.
* `Ω`: a fixed algebraic closure of ℚ, so that Gal(Ω/E) is the absolute Galois group of E.
* `New.mostFrobenii`: a filter on the triples of a place, a place of `Ω` over it and a geometric
  Frobenius element there.
* `ιℓ`: the fixed isomorphism ι from `ℂ` to `ℚ̄_ℓ`.

## Main definitions and results

* `New.Selmer.exists_diagonal_mem_norm_ge`: diagonal operators, one for each vector of a basis, are
  combined into one operator with an eigenvalue at each vector at least as large in norm.
* `New.Selmer.isRoot_hecke_chain`: if det (1 − u(g)) = 0 for all g, the Hecke polynomial at a split
  place w ∤ ℓ has the chain of roots X₀, X₀q, …, X₀q^(t−1), where q is the norm of w and
  ι(X₀) = χ(Frob_w)⁻¹.
* `New.Selmer.eventually_exists_hasRootChain`: for most Frobenius elements φ, if u has integral
  characteristic polynomials with root 1 and that of u(φ) is congruent to a product of S and ∏_{j<t}
  (X − c(φ)^j), with c the inverse cyclotomic character, for a polynomial S with ‖S(1)‖ ≥ 1, the
  rescaled Hecke polynomial is ∏ (X − q^i) times a divisor of an integral polynomial with value 1 at
  1.
* `New.Selmer.orthogonal_mem_invtSubmodule_heckePolyOnForms`, `New.Selmer.le_of_isotypic_mem`: the
  orthogonal complement of a Hecke-stable subspace Z is Hecke stable, and Z lies in a subspace N
  once every nonzero form of Z in an isotypic space lies in N.
-/

/-!
## A single operator from several diagonal operators

Take operators that are diagonal in one basis, one for each basis vector. Some integral combination
has at every basis vector an eigenvalue of norm at least that of the operator chosen for it, since
finitely many hyperplanes do not cover a space over the infinite residue field of `ℚ̄_ℓ`.
-/

section DeterminantBound

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.NormedField _root_.Submodule _root_.MvPolynomial

/-- For a square array `l p k` of elements of `ℚ̄_ℓ` there are coefficients `d p` of norm at most
one such that, for every `k`, the combination `∑ p, l p k * d p` has norm at least `‖l k k‖`. -/
lemma New.Selmer.exists_integral_combination_norm_ge {ℓ : ℕ} [ThePrime ℓ] {m : ℕ}
    (l : Fin m → Fin m → PadicAlgCl ℓ) :
    ∃ d : Fin m → PadicAlgCl ℓ, (∀ p : Fin m, ‖d p‖ ≤ 1) ∧
      ∀ k : Fin m, ‖l k k‖ ≤ ‖∑ p : Fin m, l p k * d p‖ := by
  -- Take an integral point at which each linear form `F k` has norm at least that of each of its
  -- coefficients; the coefficient of `X k` in `F k` is `l k k`.
  let F (k : Fin m) : MvPolynomial (Fin m) (PadicAlgCl ℓ) := ∑ p : Fin m, l p k • X p
  obtain ⟨d, hd⟩ : ∃ d : Fin m → (valuation (K := PadicAlgCl ℓ)).valuationSubring,
      ∀ (k : Fin m) (s : Fin m →₀ ℕ),
        valuation ((F k).coeff s) ≤ valuation (eval (fun p ↦ (d p : PadicAlgCl ℓ)) (F k)) :=
    exists_val_coeff_le_val_eval valuation F
  refine ⟨fun p ↦ d p, fun p ↦ (d p).property, fun k ↦ ?_⟩
  have h_coeff : (F k).coeff (.single k 1) = l k k := by simp [F, coeff_sum, coeff_X, Finsupp.single_left_inj one_ne_zero]
  rw [← h_coeff]
  simpa [F] using NNReal.coe_mono (hd k (.single k 1))

/-- Let `Good` be a set of operators on `Z` that contains every combination of `m` of its members
with `ℓ`-adically integral coefficients. If for each `k` the operator that is diagonal in the basis
`b` with eigenvalues `l k` lies in `Good`, then some operator in `Good`, diagonal in `b`, has
eigenvalues `μ k` with `‖μ k‖ ≥ ‖l k k‖` for every `k`. Norms are `ℓ`-adic, through the fixed
isomorphism `ιℓ` from `ℂ` to `ℚ̄_ℓ`. -/
lemma New.Selmer.exists_diagonal_mem_norm_ge {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] {m : ℕ} (b : Basis (Fin m) ℂ Z) {Good : Set (Module.End ℂ Z)}
    (h_comb : ∀ (G : Fin m → Module.End ℂ Z) (d : Fin m → PadicAlgCl ℓ),
      (∀ p : Fin m, G p ∈ Good) → (∀ p : Fin m, ‖d p‖ ≤ 1) →
        ∑ p : Fin m, ιℓ.symm (d p) • G p ∈ Good)
    (l : Fin m → Fin m → ℂ) (h_good : ∀ k : Fin m, Matrix.toLin b b (diagonal (l k)) ∈ Good) :
    ∃ μ : Fin m → ℂ, Matrix.toLin b b (diagonal μ) ∈ Good ∧
      ∀ k : Fin m, ‖ιℓ (l k k)‖ ≤ ‖ιℓ (μ k)‖ := by
  -- Take integral `d p` for which every `∑ p, l p k * d p` is as large as `l k k`. The operator
  -- with these eigenvalues is the combination of the given ones with coefficients `d p`.
  obtain ⟨d, hd_int, hd⟩ := exists_integral_combination_norm_ge fun p k ↦ ιℓ (l p k)
  let μ (k : Fin m) : ℂ := ∑ p : Fin m, ιℓ.symm (d p) * l p k
  have h_apply (e : Fin m → ℂ) (k : Fin m) : Matrix.toLin b b (diagonal e) (b k) = e k • b k :=
    (hasEigenvector_toLin_diagonal e k b).apply_eq_smul
  have h_sum : Matrix.toLin b b (diagonal μ) =
      ∑ p : Fin m, ιℓ.symm (d p) • Matrix.toLin b b (diagonal (l p)) := by
    refine b.ext fun k ↦ ?_
    simp only [h_apply, μ, LinearMap.sum_apply, LinearMap.smul_apply, smul_smul, Finset.sum_smul]
  have hμ (k : Fin m) : ιℓ (μ k) = ∑ p : Fin m, ιℓ (l p k) * d p := by simp [μ, mul_comm]
  exact ⟨μ, by simpa only [h_sum] using h_comb _ d h_good hd_int,
    fun k ↦ by simpa only [hμ] using hd k⟩

/-- Let `Λ` be an operator on a complex space `Z` of finite dimension `N`, and `ιℓ` the fixed
isomorphism from `ℂ` to `ℚ̄_ℓ`. If `c * ιℓ μ` has norm at least `ε` for every eigenvalue `μ` of
`Λ`, then `c ^ N * ιℓ (det Λ)` has norm at least `ε ^ N`. -/
lemma New.Selmer.pow_finrank_le_nnnorm_det {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (Λ : Module.End ℂ Z) (c : PadicAlgCl ℓ)
    {ε : NNReal} (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ε ≤ ‖c * ιℓ μ‖₊) :
    ε ^ finrank ℂ Z ≤ ‖c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ)‖₊ := by
  -- Over `ℂ` the determinant is the product of the roots of the characteristic polynomial, with
  -- multiplicity; these roots are the eigenvalues, and there are `finrank ℂ Z` of them.
  have h_card : Multiset.card Λ.charpoly.roots = finrank ℂ Z := by
    rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  have h_det : c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ) =
      (Λ.charpoly.roots.map fun μ ↦ c * ιℓ μ).prod := by
    rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_prod,
      Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, h_card]
  have h_norm : ‖(Λ.charpoly.roots.map fun μ ↦ c * ιℓ μ).prod‖₊ =
      (Λ.charpoly.roots.map fun μ ↦ ‖c * ιℓ μ‖₊).prod :=
    (map_multiset_prod (nnnormHom (α := PadicAlgCl ℓ)) _).trans (by rw [Multiset.map_map]; rfl)
  rw [h_det, h_norm, ← h_card, ← Multiset.card_map fun μ ↦ ‖c * ιℓ μ‖₊]
  refine Multiset.pow_card_le_prod (Multiset.forall_mem_map_iff.2 fun μ hμ ↦ h_eig μ ?_)
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly Λ μ).2 (Polynomial.isRoot_of_mem_roots hμ)

end DeterminantBound

namespace New.Selmer

/-!
## The Hecke polynomial as a chain times an integral factor

Congruences are coefficientwise modulo the maximal ideal of the integers of ℚ̄_ℓ (norm < 1).
-/

/-!
## Hecke-stable subspaces of forms: orthogonal complements, eigenforms

Hecke-stable subspaces Z of the space `New.DescentPair.FormV` of forms on the definite space V of a
descent pair (`New.DescentPair`); `New.DescentPair.heckePolyOnForms` is the Hecke polynomial at a
split place as an operator.
-/

section HeckeStableSubspaces

open _root_.GRHReadable.New.Patching _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule

/-- Let `O` be a descent pair over the CM field E = `D.E` of admissible data `D`, and `Z` a subspace
of `O.FormV`, the forms of the level and weight of `O` on its definite space, with their inner
product. For a split place w the operator `O.heckePolyOnForms` is the Hecke polynomial
∑ᵢ (−X)^i q^(i(i−1)/2) T_{w,i}, evaluated at the complex number `X`. If `Z` is stable under these
operators for all X at all split w off the places of `O` and their conjugates, then so is its
orthogonal complement. -/
lemma orthogonal_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {Z : Submodule ℂ O.FormV}
    (hZ_stable : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule)
    (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ) :
    Zᗮ ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule := by
  -- The adjoint of a Hecke operator at `w` is a Hecke operator at `star w`, and it preserves `Z`.
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine fun y hy ↦ (mem_orthogonal Z _).2 fun z hz ↦ ?_
  have hS' : star w ∉ O.places.conjClosure := by simpa [Set.conjClosure, and_comm] using hS
  have h_adj : inner ℂ (O.heckePolyOnForms hw hS X y) z =
      inner ℂ y (O.heckePolyOnForms (star_injective.ne hw) hS' (star X) z) :=
    innerAt_heckePolyOnForms (.refl ℂ) y z hw hS hS' X
  rw [inner_eq_zero_symm, h_adj, inner_eq_zero_symm]
  exact (mem_orthogonal Z y).1 hy _ (hZ_stable (star w) (star_injective.ne hw) hS' (star X) hz)

/-- Let `O` be a descent pair over the CM field E = `D.E` of admissible data `D`, and `Z`, `N`
subspaces of `O.FormV`, the forms of the level and weight of `O` on its definite space
V = `stdSpace D.E n`. Let `Z` be stable under the Hecke polynomial operators `O.heckePolyOnForms`,
evaluated at any complex X, at all split places off the places of `O` and their conjugates. If every
form of `Z` that, viewed as a smooth form on V, is nonzero and lies in an isotypic space lies in
`N`, then `Z ≤ N`. -/
lemma le_of_isotypic_mem {P : Parameters} {D : Data P} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {Z N : Submodule ℂ O.FormV}
    (hZ_stable : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule)
    (h_iso : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), ∀ v : O.FormV, v ∈ Z →
      v.toSmoothForm ∈ x.val ∧ v.toSmoothForm ≠ 0 → v ∈ N) : Z ≤ N := by
  classical
  -- View the forms as smooth forms. The image `Z'` of `Z` is spherical off the chosen places `S`
  -- and stable under the Hecke operators off `S` and its conjugate, so it is spanned by eigenforms;
  -- these lie in `N`.
  let S : Finset (FinPlace D.E) := Finset.univ.image O.placeAt
  have hS : (S : Set (FinPlace D.E)) = O.places := by simp [S]
  let Z' : Submodule ℂ ((stdSpace D.E n).forms (O.columnCount, O.detExp)) := Z.map toSmoothForm
  let τ : Representation ℂ _ ((stdSpace D.E n).forms (O.columnCount, O.detExp)) :=
    (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
  have h_sph : Z' ≤ levelSpace τ (stdLevel D.E n ⊓ Gf.trivialOn n S) := by
    -- An integral point `g` that is trivial at `S` lies in the level, so it fixes every form.
    rintro _ ⟨y, -, rfl⟩
    refine mem_levelSpace.2 fun ⟨g, hg⟩ ↦ ?_
    have h_level : g ∈ levelOf O.placeAt ⊥ := inf_trivialOn_le_levelOf (by rwa [hS] at hg)
    have h_fix : τ g (toSmoothForm y) = toSmoothForm y :=
      Subtype.ext (congrArg Subtype.val (y.algFormRep_eq_self_of_mem h_level))
    simpa using h_fix
  have h_stable (w : FinPlace D.E) (hw : star w ≠ w) (h_out : w ∉ S) (h_out' : star w ∉ S)
      (i : ℕ) : ∀ f ∈ Z', heckeSplit τ (w := w) hw i f ∈ Z' := by
    rintro _ ⟨y, hy, rfl⟩
    have h_off : w ∉ O.places.conjClosure := by simp [← hS, h_out, h_out']
    have h_poly (X : ℂ) : heckePolyOp τ hw X (toSmoothForm y) ∈ Z' :=
      ⟨O.heckePolyOnForms hw h_off X y, hZ_stable w hw h_off X hy, rfl⟩
    -- The operators sending `toSmoothForm y` into `Z'` form a subspace with all the Hecke
    -- polynomial operators in it, hence with every `heckeSplit` in it.
    exact heckeSplit_mem_of_heckePolyOp (Z'.comap (.applyₗ (toSmoothForm y))) h_poly i
  rw [← map_le_map_iff_of_injective (f := toSmoothForm) Subtype.val_injective]
  refine (le_span_isSphericalOff Z' h_sph h_stable).trans (span_le.2 ?_)
  rintro _ ⟨⟨v, hv, rfl⟩, Q, h_eig⟩
  obtain ⟨x, hx⟩ := exists_isotypic_of_isSphericalOff h_eig
  exact ⟨v, h_iso x v hv hx, rfl⟩

end HeckeStableSubspaces

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TraceRelations
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Constants, trace relations, lattices and local defects for Ribet's method

This file fixes the constants of Ribet's method: the bound `New.Selmer.oddClassBound` for the odd
classes, the local defect bound, the error term `New.Selmer.denominatorError` and the clearing
bound `New.Selmer.clearingBound`. It checks the trace relations and chooses block diagonal lattices
for representations with the trace of a twisted main summand plus `t` powers of the cyclotomic
character. It adds up the crystalline colengths of the summands and bounds the local defects.
Here `New.ellVal` is the valuation on `ℚ̄_ℓ` with `ellVal ℓ = 1`, with negative values replaced
by 0, and `New.inertiaAbove S` is the union of the inertia groups above `S`. The primes
`p₀ = D.levelPrime 0` and `p₁ = D.levelPrime 1` give the principal level.

## Main definitions and results

* `New.Selmer.exists_blockDiagonal_lattice`: let the trace form be non-degenerate on the span of the
  image of `R'`, let `R'` have the trace of the twisted main summand `ψ R` plus the characters
  `O(-e)`, `e < t`, and let the twisted lattice `ψ' R₀` span all matrices over `O`. Then `R'` has a
  lattice that is block diagonal with summands `ψ' R₀` and the characters.
* `New.Selmer.crystallineColength_le_sum_dualDefect`: at each place `v` above `ℓ` let the lattices
  of all `u x` and of `ρ` lie in the class `InClass (F v) (C v) (U v)`. Then the crystalline members
  have colength, among Ribet's cocycles modulo `ℓ ^ M`, at most the sum over `v` of the defects
  `dualDefect`.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`; their
  `normLength` is length over `O`, scaled so that `O/ℓ` has length 1.
* `New.Selmer.tateTwist`: the rank-one representation `O(-e)`, given by the power `e` of the inverse
  `New.Selmer.cyclotomicInv` of the cyclotomic character.
* `New.Selmer.crystallineColength`: the length of the cocycles of a summand that obey the linear
  relations among the `u x g - 1`, modulo those that obey the crystalline relations above `ℓ`.
* `New.Selmer.IsLiftSetting`: a descent pair `V` (`New.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `New.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.

## Relation to the literature

The torsion cocycles that Ribet's method produces in the summands of a lift's Galois representation
need not reduce from crystalline ones. Local duality and a case analysis on ℓ bound their total
distance from the crystalline condition, over all summands and places above ℓ, by an explicit bound.
It is known that torsion crystalline classes can miss reductions of crystalline ones by a bounded
defect that vanishes for small weights. Related work: Sweeting, Bloch–Kato conjecture for
four-dimensional symplectic representations, 2025; Chang–Diamond, Extensions of rank one
(φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois representations and a conjecture of Fontaine,
2007.
-/

namespace New.Selmer

section RibetElement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

section Constants

variable {P : Parameters} (D : Data P) (ℓ : ℕ)

/-- The error term `denominatorError D ℓ` is the cast of a natural number, a combination of the
`ℓ`-adic valuations of `oddClassBound D` and `D.chosenGroupOrder`. -/
lemma denominatorError_eq_natCast :
    denominatorError D ℓ =
      ((D.t * padicValNat ℓ (oddClassBound D) + 8 * D.f * D.t * padicValNat ℓ D.chosenGroupOrder +
        2 * padicValNat ℓ D.chosenGroupOrder +
        ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * padicValNat ℓ D.chosenGroupOrder : ℕ) :
          ℝ≥0∞) := by
  simp [denominatorError]

lemma denominatorError_ne_top : denominatorError D ℓ ≠ ⊤ :=
  (denominatorError_eq_natCast D ℓ).trans_ne (ENNReal.natCast_ne_top _)

variable {D ℓ}

/-- Let `1 ≤ r' ≤ D.r` and `t' ≤ D.t`. Let `sel` and `ram` be at most the allowance
`e'_ℓ = twistError ℓ D`. Then `sel + 2 t' ram + r' loc_ℓ + e_ℓ + v_ℓ(N) ≤ r' β_ℓ`. Here
`N = D.chosenGroupOrder` is a product of orders of general linear groups over residue fields,
`loc_ℓ = localDefectBound D ℓ` bounds the local defect above `ℓ` per unit of rank,
`e_ℓ = denominatorError D ℓ` is an error term, and `β_ℓ = clearingBound D ℓ` is by definition
`loc_ℓ + (1 + 2 D.t) e'_ℓ + e_ℓ + v_ℓ(N)`. -/
lemma add_denominatorError_le_mul_clearingBound {r' t' : ℕ} (hr' : r' ∈ Set.Icc 1 D.r)
    (ht' : t' ≤ D.t) {sel ram : ℝ≥0∞} (h_sel : sel ≤ twistError ℓ D)
    (h_ram : ram ≤ twistError ℓ D) :
    sel + 2 * t' * ram + r' * localDefectBound D ℓ + denominatorError D ℓ +
      padicValNat ℓ D.chosenGroupOrder ≤ r' * clearingBound D ℓ := by
  set err : ℝ≥0∞ := ↑(twistError ℓ D)
  set loc : ℝ≥0∞ := ↑(localDefectBound D ℓ)
  set v : ℝ≥0∞ := ↑(padicValNat ℓ D.chosenGroupOrder)
  have h_one : (1 : ℝ≥0∞) ≤ r' := Nat.one_le_cast.2 hr'.1
  calc
    _ ≤ err + 2 * D.t * err + r' * loc + denominatorError D ℓ + v := by gcongr
    _ = r' * loc + 1 * ((1 + 2 * D.t) * err + denominatorError D ℓ + v) := by ring
    _ ≤ r' * loc + r' * ((1 + 2 * D.t) * err + denominatorError D ℓ + v) := by gcongr
    _ = r' * clearingBound D ℓ := by
      simp [clearingBound, err, loc, v, coe_toNNReal (denominatorError_ne_top D ℓ), mul_add,
        add_assoc]

end Constants

end RibetElement

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.BaseLevelOfLabel
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Representation end GRHReadable.Representation
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Base data whose forms contain those with given labels in a lift setting

Let `O` be a descent pair (`New.DescentPair`): hermitian spaces `W` and `V` with bases `r` and `n`,
with chosen places, twist places, weights and a character. Let `c` be a tuple of labels
(polynomials over the residue fields) at the chosen places, forming a lift setting with a twist `ϑ`
(`New.Selmer.IsLiftSetting`); `typeProjection O c` is the idempotent on forms that cuts out the
labels `c`.

* `New.Selmer.IsFormOfType`, `New.Selmer.IsFormOfType.isRepOfType_normalisedRep`: the eigenforms
  of type `c` with the level and character of `O` off a set of places, and their normalised
  representations as representations of a type.
* `New.Selmer.exists_baseLevel`: base data (`New.Patching.BaseLevel`) whose forms contain the image
  of the idempotent and whose eigensystems have normalised representations that are representations
  of a type with a quadratic relation on inertia, when the modulus of `ϑ` is auxiliary; also,
  `New.Data.chosenGroupOrder` times the idempotent keeps integral forms.
* `New.Selmer.normalisedJumps_eq_range_add_map`: the Hodge–Tate jumps of the normalised
  representations are, when the rank of the larger space is even, `0, …, t - 1` and the
  `(t - 1) / 2 ∓ (λ_c + κ')`, where `t` is the difference of the ranks, `λ` the parameter on the
  smaller space and `-κ'` the weight of the character.

Notions from other files:
* `New.levelSpace`: the vectors `v` of a representation `π` with `π k v = χ k • v` for all `k` in
  the subgroup `K`.
* `New.Gf.componentOn`: keeps the components of an element at the places of `S` and their
  conjugates, and replaces the others by 1.
* `New.DescentPair.columnCount`: the weight datum `(τ, i) ↦ k⁺(τ, i) + k⁻(τ, n − i)` of forms on the
  definite space of rank `n`, with `k⁺`, `k⁻` the two weights of the pair.
* `New.DescentPair.FormV`: the algebraic forms on the definite space of rank `n` with the weight
  `(O.columnCount, O.detExp)`, the level group and the level character `O.levelChar` of the pair
  `O`.
* `New.DescentPair.chosenGLRep`: the action of `∏ GL_r(k_w)`, over the chosen places `w`, on the
  vectors of `π` with the level and character of `O`, twisted by `∏ ψ_w (det g_w)`, where `ψ_w` is
  the character `O.tamePart w` of the residue field `k_w`.
* `New.levelOf`, `New.descentResidueLevel`, `New.DescentPair.levelChar`: the level of `O` is the
  group of integral elements whose reductions at its places lie in `descentResidueLevel`;
  `levelChar` is its character.
* `New.Data.chosenGroupOrder`: the order of a product of groups `GL` over the residue fields of the
  chosen places of `D`; `New.Patching.BaseLevel.ellIntegralForms`: the forms whose values at the
  points integral above `ℓ` are sent to `ℓ`-adic integers by `ιℓ : ℂ ≃ ℚ̄_ℓ`.
* `New.HasProductLabel`: a label of a form at a place, made from a polynomial and characters of
  blocks of given sizes; `New.faithfulChar`: the faithful character by which it is formed.
* `New.Selmer.IsRepOfType`: a conjugate self-dual representation of given jumps and level on which
  inertia at the chosen places acts through the roots of the labels; `New.Selmer.normalisedRep`: the
  twist of a representation by `normalizingAvatar O`; `ϑ.invAvatar`: the `ℓ`-adic avatar of `ϑ⁻¹`
  over `D.E`.
-/

namespace New.Selmer

open _root_.GRHReadable.New.Patching _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Representation _root_.Representation _root_.MonoidAlgebra _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLevel _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Space

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section

variable {O : DescentPair D.E r n} [DecidableEq n]

/-- Let `v` have the level and character of the pair `O` under `π`, and let
`ψ_i = O.tamePart (O.chosenPlace i)`, a character of the residue field of the `i`-th chosen place.
The element `a` of the group algebra of `O.ChosenGL r = ∏ i, GL_r` of these residue fields acts on
`v` through `O.chosenGLRep π` as the sum over `g` of `a g` times `∏ i, ψ_i (det (g i))` times `π`
of the chosen lift of `diag (g, 1)`. -/
lemma coe_asAlgebraHom_chosenGLRep_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (Gf D.E n) W) (a : MonoidAlgebra ℂ (O.ChosenGL r))
    (v : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar) :
    ((O.chosenGLRep π).asAlgebraHom a v).val = ∑ g ∈ a.coeff.support, a.coeff g •
        (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
          π (liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) v := by
  simp [DescentPair.chosenGLRep, levelRep, asAlgebraHom_def, lift_apply, Finsupp.sum]

open scoped _root_.Classical in
/-- An element of the finite adelic group that is supported at the places of `O` and their
conjugates equals its components there (`componentOn`). -/
lemma componentOn_places_eq_self {k : Gf D.E n} (hk : k ∈ supportedOn n O.places) :
    componentOn n O.places.toFinset k = k :=
  Gf.ext (by simp_all)

open scoped _root_.Classical in
/-- Let `π` be right translation (`formTranslation`) of forms of weight `(O.columnCount, O.detExp)`
by the components at the places of `O` and their conjugates (`componentOn`, which puts `1` at all
other places). A form `y` of `O` (`O.FormV`: a form of this weight with the level group and
character of `O`), regarded as a form of that weight (`y.toSmoothForm`), has this level and
character also under `π`. The reason is that taking components does not change the reductions at
the places of `O`, on which alone the level group and its character depend. -/
lemma toSmoothForm_mem_levelSpace_componentOn (y : O.FormV) :
    y.toSmoothForm ∈ levelSpace (((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)).comp
        (componentOn n O.places.toFinset))
      (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar := by
  intro k
  let k₀ : stdLevel D.E n :=
    ⟨componentOn n O.places.toFinset k, componentOn_mem_stdLevel (levelOf_le_stdLevel k.property)⟩
  -- It suffices that `k₀` and `k` have the same reduction at each place `O.placeAt j`.
  refine levelSpace_levelOf_apply y.property k₀ _ (funext fun j ↦ ?_)
  have h_eq : atPlace (O.placeAt j) (k₀ : Gf D.E n) = atPlace (O.placeAt j) (k : Gf D.E n) := by
    -- Splitting the range of `O.placeAt` would hide that `O.placeAt j` lies in it.
    simp [k₀, -Sum.elim_range]
  exact (stdLevel.reduceAt _).div_mem_ker_iff.1 (reduceAt_eq_one_of_atPlace (by simp [h_eq]))

open scoped _root_.Classical in
/-- Let `ψ_i = O.tamePart (O.chosenPlace i)`, a character of the residue field of the `i`-th chosen
place. For a form `y` of `O`, the projection `typeProjection O c y` is the sum over `g` of the
coefficient at `g` of the idempotent `tupleIdem r c` of the labels `c`, times
`∏ i, ψ_i (det (g i))`, times the right translate of `y` by the components at the places of `O` of
the chosen lift of `diag (g, 1)`. -/
lemma toSmoothForm_typeProjection (c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X])
    (y : O.FormV) : (typeProjection O c y).toSmoothForm =
      ∑ g ∈ (tupleIdem r c).coeff.support, (tupleIdem r c).coeff g •
        (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
          (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
            (componentOn n O.places.toFinset
            (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))) y.toSmoothForm := by
  -- The action of a single `g` on forms, by the definition of `O.formAction`.
  have h_action (g : O.ChosenGL r) : (O.formAction g y).toSmoothForm =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
        (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
          (liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) y.toSmoothForm := rfl
  -- The chosen lift is supported at the places of `O`, so it equals its components there.
  simp only [componentOn_places_eq_self, liftResidue_mem_supportedOn, ← h_action]
  simp [typeProjection, DescentPair.groupAlgAction, asAlgebraHom_def, lift_apply, Finsupp.sum]

/-- Let the labels `c` at the chosen places of `O` form a lift setting with the twist `ϑ`. Let the
form `y` of `O` be integral above `ℓ`: `ιℓ` sends its values at the points integral above `ℓ` to
`ℓ`-adic integers. Then so is `D.chosenGroupOrder` times the projection `typeProjection O c y` of
`y` by the idempotent of `c`. -/
lemma chosenGroupOrder_nsmul_typeProjection_mem_ellIntegralForms {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (y : O.FormV) (hy : y.toSmoothForm ∈ BaseLevel.ellIntegralForms) :
    D.chosenGroupOrder • (typeProjection O c y).toSmoothForm ∈ BaseLevel.ellIntegralForms := by
  classical
  -- `D.chosenGroupOrder` clears the denominator `Nat.card (O.ChosenGL r)` of the idempotent. Each
  -- remaining term is a natural number times an algebraic integer, a root of unity and a value of
  -- `y` at a point that is integral above `ℓ`.
  intro x hx i
  obtain ⟨t, ht⟩ : Nat.card (O.ChosenGL r) ∣ D.chosenGroupOrder := by
    rw [h_lift.toLevelPlaces_eq]
    exact D.card_GL_dvd_chosenGroupOrder (h_lift.rank_le.left.trans D.nat_le_of_hasLogBound)
  have h_coef (g : O.ChosenGL r) : ‖ιℓ (Nat.card (O.ChosenGL r) * (tupleIdem r c).coeff g)‖ ≤ 1 :=
    norm_le_one_of_isIntegral ιℓ.toRingHom
      ((isCentralProj_tupleIdem c).isChar_card_mul_coeff.isIntegral g)
  have h_root (g : O.ChosenGL r) : ‖ιℓ (∏ j, O.tamePart (O.chosenPlace j) (g j).val.det)‖ ≤ 1 :=
    (ιℓ.toRingHom.isOfFinOrder (O.isOfFinOrder_prod_tamePart_det g)).norm_eq_one.le
  -- `val g` is the value at `x`, `i` of the translate of `y` by the components of `g`.
  let val (g : stdLevel D.E n) : ℂ := ((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
    (componentOn n O.places.toFinset g) y.toSmoothForm).val x i
  have h_val (g : stdLevel D.E n) : ‖ιℓ (val g)‖ ≤ 1 :=
    hy _ (mul_mem hx (stdLevel_le_localLevel (componentOn_mem_stdLevel g.property))) i
  have h_sum : ιℓ ((D.chosenGroupOrder • (typeProjection O c y).toSmoothForm).val x i) =
      ∑ g ∈ (tupleIdem r c).coeff.support,
        t * (ιℓ (Nat.card (O.ChosenGL r) * (tupleIdem r c).coeff g) *
          (ιℓ (∏ j : O.ChosenIndex, O.tamePart (O.chosenPlace j) (g j).val.det) *
            ιℓ (val (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))))) := by
    simp [val, toSmoothForm_typeProjection, ht, Finset.mul_sum, mul_assoc, mul_left_comm _ (t : ℂ)]
  rw [h_sum]
  exact NormedField.valuation.integer.sum_mem fun g _ ↦
    mul_mem (natCast_mem _ t) (mul_mem (h_coef g) (mul_mem (h_root g) (h_val _)))

end

variable {O : DescentPair D.E r n} [DecidableEq n]

/-- If `π` agrees with the translation of forms on the elements supported at the places of `O`, then
it does so on the local group at each such place. -/
lemma apply_ofSplitPlace_eq_formTranslation
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp))}
    (hπ : ∀ k ∈ supportedOn n O.places, π k = (stdSpace D.E n).formTranslation
      (O.columnCount, O.detExp) k)
    (j : O.ChosenIndex ⊕ O.TwistIndex) (k : GL n (LocField (O.placeAt j))) :
    π (ofSplitPlace (O.apart.star_ne j j) k) =
      (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
        (ofSplitPlace (O.apart.star_ne j j) k) :=
  hπ _ (supportedOn_mono (by simp [-Sum.elim_range]) (ofSplitPlace_mem_supportedOn _ k))

/-- Let `π` be a representation on forms of weight `(O.columnCount, O.detExp)` that agrees with
right translation on the elements supported at the places of `O`, and let `u` have the level and
character of `O` under `π`. Let `w = O.twistPlace i` be one of the twist places of the pair, and
`ψ_w = O.tamePart w`, a character of its residue field. Then `u` satisfies
`New.Selmer.HasTwistParahoricType` at `i`: an integral matrix at `w` whose reduction keeps the span
of the indices outside `range O.incl` multiplies `u` by `ψ_w⁻¹` of the determinant of the block of
that reduction on `range O.incl`. -/
lemma hasTwistParahoricType_levelSpace
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp))}
    (hπ : ∀ k ∈ supportedOn n O.places, π k = (stdSpace D.E n).formTranslation
      (O.columnCount, O.detExp) k)
    (u : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar)
    (i : O.TwistIndex) : HasTwistParahoricType O u.val.val i := by
  classical
  have hw : (O.placeAt (.inr i)).IsSplit := O.apart.star_ne (.inr i) (.inr i)
  let β : n → Fin 3 := fun a ↦ if a ∈ range O.incl then 2 else 1
  -- The twist place is `O.placeAt (.inr i)`.
  change HasParahoricType u.val.val hw (ρ := Empty) .ofIsEmpty β 1
    ![1, (O.tamePart (O.placeAt (.inr i)))⁻¹] fun _ : GL Empty (ResField (O.placeAt (.inr i))) ↦
      u.val.val
  refine ⟨by simp [β, ite_eq_iff], fun k _ hk _ ↦ ?_⟩
  -- The reduction of `k` lies in `descentResidueLevel`, so `k` acts by the value of
  -- `O.residueLevelChar`.
  have hk_mem : Pi.mulSingle (.inr i) (reduceGL k) ∈ descentResidueLevel O.toLevelPlaces O.incl :=
    (mulSingle_mem_pi ..).2 fun _ ↦
      (mem_rangeParabolic_iff _).2 fun a b hb ↦ hk (by simp_all [β])
  -- Only the place `i` contributes to the product that defines `O.residueLevelChar`.
  have h_char : O.residueLevelChar ⟨Pi.mulSingle (.inr i) (reduceGL k), hk_mem⟩ =
      (O.tamePart (O.placeAt (.inr i)))⁻¹ ((reduceGL k).val.submatrix O.incl O.incl).det := by
    refine (Fintype.prod_eq_single i fun j hj ↦ ?_).trans (by simp [-Sum.elim_inr])
    simp [Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne hj), -Sum.elim_inr]
  have h_act : π (ofSplitPlace hw k.val) u.val =
      O.residueLevelChar ⟨Pi.mulSingle (.inr i) (reduceGL k), hk_mem⟩ • u.val :=
    levelSpace_levelOf_apply u.property _ ⟨_, hk_mem⟩
      (reduceFamily_ofSplitPlace (w := O.placeAt) (.inr i) k)
  rw [apply_ofSplitPlace_eq_formTranslation hπ, h_char] at h_act
  refine (congrArg Subtype.val h_act).trans ?_
  -- Block `2` of `reduceGL k` is the block on the range of `O.incl`, up to a renumbering.
  have h_det : ((reduceGL k).val.submatrix O.incl O.incl).det =
      (blockHom β 2 ⟨reduceGL k, hk⟩).val.det :=
    det_submatrix_equiv_self (O.incl.toEquivRange.trans (.subtypeEquivProp (by simp [β])))
      (blockHom β 2 ⟨reduceGL k, hk⟩).val
  simp [h_det, MulChar.one_apply, GeneralLinearGroup.det_ne_zero, -Sum.elim_inr]

open scoped _root_.Classical in
/-- Let `B` be base data at the places of `O`. The maximal level (`levelOf` of the empty family),
acting through its components off these places and their conjugates (`B.repOff`), fixes every form
of `O`. -/
lemma toSmoothForm_mem_levelSpace_repOff {m : ℕ}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) m)
    (hB : B.places = O.places.toFinset) (y : O.FormV) :
    y.toSmoothForm ∈ levelSpace B.repOff (levelOf (![] : Fin 0 → FinPlace D.E) ⊥) 1 := by
  intro k
  -- These components lie in the maximal level and are trivial at the places of `O`.
  have h_triv : componentOn n (Set.conjClosure B.places)ᶜ k ∈ trivialOn n (range O.placeAt) := by
    simp_all [-Sum.elim_range]
  rw [MonoidHom.one_apply, one_smul]
  exact y.algFormRep_eq_self_of_mem
    (inf_trivialOn_le_levelOf ⟨componentOn_mem_stdLevel (levelOf_le_stdLevel k.property), h_triv⟩)

/-- Let `T` commute with `π k` for all `k` in the maximal level. Then `T` keeps the vectors with the
level and character of `O` under `π`, and commutes there with the action of each element `a` of the
group algebra of `O.ChosenGL r`. -/
lemma exists_mem_levelSpace_chosenGLRep_map_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf D.E n) W} {T : Module.End ℂ W}
    (hT : ∀ k : stdLevel D.E n, Commute (π k) T) (a : MonoidAlgebra ℂ (O.ChosenGL r))
    (v : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar) :
    ∃ hTv : T v ∈ levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar,
      ((O.chosenGLRep π).asAlgebraHom a ⟨T v, hTv⟩).val =
        T ((O.chosenGLRep π).asAlgebraHom a v) := by
  refine ⟨map_mem_levelSpace_of_commute v.property fun k ↦ hT ⟨k, levelOf_le_stdLevel k.property⟩,
    ?_⟩
  have h_comm (k : stdLevel D.E n) : π k (T v) = T (π k v) := LinearMap.congr_fun (hT k).eq v
  simp [coe_asAlgebraHom_chosenGLRep_apply, h_comm]

/-- Fix a prime `ℓ` with an isomorphism `ιℓ : ℂ ≃ ℚ̄_ℓ`, data `D` (among them a CM field `D.E`, two
primes `p₀`, `p₁` given by `D.levelPrime`, and a level `N = D.N`), and a descent pair `O`: hermitian
spaces with bases `r` and `n`, `card r < card n`, with chosen and twist places, weights and a
character. The weight `(O.columnCount, O.detExp)` of its forms on the larger space is given by
column numbers and a power of the determinant. Let `c` be labels at the chosen places that form a
lift setting with the twist `ϑ`. Let `ϑ.Q` be auxiliary: its places have prime norm, neither they
nor their conjugates divide `ℓ p₀ p₁ N` (`badPlaces D ℓ`), and the conjugates are not in `ϑ.Q`.

Then there are jumps `J` and base data `B` of that weight with three properties.
* (a) The projections `typeProjection O c y` of forms `y` of `O` by the idempotent of the labels `c`
  are forms of `B` with no extra level.
* (b) If `y` is integral above `ℓ`, so is `D.chosenGroupOrder • typeProjection O c y`.
* (c) Let `u` be a finite family of places outside `badPlaces D ℓ`, let `x` be an eigensystem of `B`
  of level `u`, and `R = normalisedRep O x.galRep` its representation twisted by
  `normalizingAvatar O`, the avatar of the inverse of the character of `O` with weight `-card r`.
  Then `R` satisfies `IsRepOfType` with jumps `J`, the level being `ϑ.Q`, `range u` and their
  conjugates: it is conjugate self-dual up to twist, has the local properties of
  `IsConjSelfDualOfLevel` off the level, and inertia at the chosen places acts through the roots of
  `scaledTypePoly O c i` (`c i` with roots scaled according to `(O.tamePart _)⁻¹`) times
  `(X - 1) ^ O.rankDiff`. Each `g` in the inertia above `ϑ.Q` and its conjugate satisfies
  `(R g - ϑ.invAvatar g) (R g - 1) = 0`. -/
lemma exists_baseLevel [Nonempty n] {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) :
    ∃ J : (D.E →+* ℂ) → Multiset ℤ,
      ∃ B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder,
      -- (a)
      (∀ y ∈ (typeProjection O c).range,
        y.toSmoothForm ∈ B.formsOfLevel (![] : Fin 0 → FinPlace D.E)) ∧
      -- (b)
      (∀ y : O.FormV, y.toSmoothForm ∈ BaseLevel.ellIntegralForms →
        D.chosenGroupOrder • (typeProjection O c y).toSmoothForm ∈ BaseLevel.ellIntegralForms) ∧
      -- (c)
      ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ badPlaces D ℓ) →
        ∀ x ∈ B.Eigensystem u,
        let R : GalRep ℓ D.E n := normalisedRep O x.galRep
        -- `R` is a representation of a type for the scaled type polynomials of `c`,
        IsRepOfType O O.rankDiff J
          (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
          (Set.conjClosure ϑ.Q ∪ (range u).conjClosure) R ∧
        -- and inertia at the auxiliary places satisfies a quadratic relation
        ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
          ((R g).val - ϑ.invAvatar g • 1) * ((R g).val - 1) = 0 := by
  classical
  -- Let `π` act on forms through the components at the places `O.places` only. The space `Y`
  -- consists of the forms with the level and character of `O` under `π` that the idempotent `ρ` of
  -- the labels `c` fixes.
  let F : Submodule ℂ (Gf D.E n → WeylIndex n O.columnCount → ℂ) :=
    (stdSpace D.E n).forms (O.columnCount, O.detExp)
  let π : Representation ℂ (Gf D.E n) F :=
    ((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)).comp
      (componentOn n O.places.toFinset)
  have hπ (k : Gf D.E n) (hk : k ∈ supportedOn n O.places) :
      π k = (stdSpace D.E n).formTranslation (O.columnCount, O.detExp) k :=
    congrArg (formTranslation _ _) (componentOn_places_eq_self hk)
  let V : Submodule ℂ F :=
    levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar
  let ρ : Module.End ℂ V := (O.chosenGLRep π).asAlgebraHom (tupleIdem r c)
  let Y : Submodule ℂ F := (ρ.eqLocus 1).map V.subtype
  -- An operator that commutes with `π` on the maximal level commutes with `ρ`, so it keeps `Y`.
  have hY (T : Module.End ℂ F) (hT : ∀ k : stdLevel D.E n, Commute (π k) T) : Y ≤ Y.comap T := by
    rintro _ ⟨u, h_fixed : ρ u = u, rfl⟩
    obtain ⟨hTu, h_comm⟩ : ∃ hTu : T u.val ∈ V, (ρ ⟨T u.val, hTu⟩).val = T (ρ u).val :=
      exists_mem_levelSpace_chosenGLRep_map_eq hT (tupleIdem r c) u
    rw [h_fixed] at h_comm
    exact ⟨⟨T u.val, hTu⟩, Subtype.ext h_comm, rfl⟩
  let B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder :=
    { places := O.places.toFinset, forms := Y, map_mem_forms := hY
      exists_level := ⟨levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl), O.levelChar,
        isOpen_levelOf, V.map_subtype_le (ρ.eqLocus 1)⟩
      card_aut_dvd := D.card_classAut_dvd_chosenGroupOrder h_lift.card_le le_rfl }
  refine ⟨normalisedJumps O, B, fun y hy ↦ ?_,
    chosenGroupOrder_nsmul_typeProjection_mem_ellIntegralForms h_lift, ?_⟩
  · -- On the form of `y`, the idempotent `ρ` acts as `typeProjection O c`, which fixes `y`.
    let u : V := ⟨y.toSmoothForm, toSmoothForm_mem_levelSpace_componentOn y⟩
    have h_proj : (ρ u).val = (typeProjection O c y).toSmoothForm := by
      rw [coe_asAlgebraHom_chosenGLRep_apply, toSmoothForm_typeProjection]
      simp only [π, u, MonoidHom.comp_apply]
    rw [IsLiftSetting.typeProjection_eq_self_of_mem_range hy] at h_proj
    exact ⟨⟨u, Subtype.ext h_proj, rfl⟩, toSmoothForm_mem_levelSpace_repOff B rfl y⟩
  · -- The system `x` contains a nonzero form `u` in `Y`, an eigenform to which `x.galRep` is
    -- attached.
    rintro K _ U hU x ⟨f, ⟨hx, hf⟩, hf_ne⟩
    obtain ⟨u, hu, rfl⟩ : ∃ u : V, ρ u = u ∧ u.val = f := hf.left
    have h_eig : IsEigenform u.val.val x.heckePolyAt := x.isEigenform hx hf_ne
    have h_att : GaloisRep.Attached x.heckePolyAt x.galRep := x.attached_galRep hx hf_ne
    -- Off `range U`, the places of `O` and their conjugates, `u` has maximal level.
    have h_form : IsFormOfType O c (range U) u.val x.heckePolyAt := by
      refine ⟨h_eig, u.property, hu, fun v hv hv_star g ↦ ?_⟩
      exact congrArg Subtype.val (levelSpace_le_sphericalAt (by simpa [B] using hv)
        (by simpa [B] using hv_star) (BaseLevel.formsOfLevel_le_levelSpace hf) g)
    exact ⟨h_form.isRepOfType_normalisedRep h_lift hQ (forall_mem_range.2 hU) h_att,
      normalisedRep_quadratic_on_inertia h_lift hQ h_eig h_att
        (hasTwistParahoricType_levelSpace hπ u)⟩

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.DenominatorBound
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.OddPart end GRHReadable.New.OddPart
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Patching.Isotypic end GRHReadable.New.Patching.Isotypic
namespace GRHReadable.New.Selmer.IsLiftSetting end GRHReadable.New.Selmer.IsLiftSetting
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The bound for denominators

The bound that Ribet's method gives for the denominator of the orthogonal projection to `Z`: an
operator on `Z`, with eigenvalues of bounded valuation, takes the projection of every integral form
orthogonal to the false lifts to an integral form. `O` is a descent pair of hermitian spaces of
ranks `r < n` (`New.DescentPair`). `Z` is a subspace of its forms spanned by vectors in the ranges
of the idempotents `New.Selmer.typeProjection O c` of types `c` in lift setting.

The *chain* at a place of norm `q` is `∏ (X - q ^ i)`, `i < t'`, with `t' = O.rankDiff`.

* `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts`: a form orthogonal
  to the false lifts differs from its projection to `Z`, in each type, only outside the weak lifts.
* `New.Selmer.exists_operator_ellVal_le_liftValuationBound`: the bound for denominators. An operator
  on `Z` preserves the Hecke eigenspaces, has eigenvalues of valuation at most
  `New.Selmer.liftValuationBound` and takes projections of integral forms orthogonal to the false
  lifts to integral forms.
* `New.Selmer.denominatorLe_clearingBound`: if `Z` is spanned by lifts whose twisted main summands
  have small Selmer groups with divisible coefficients (`New.Selmer.IsLiftGenerator`), then
  `New.Selmer.DenominatorLe` holds with exponent `β log ℓ`, where
  `β = New.Selmer.clearingBound D ℓ`. Its operator is `D.chosenGroupOrder` times that of
  `exists_operator_ellVal_le_liftValuationBound` (`New.Selmer.exists_operator_det_clearingBound`).

Notions from other files:
* `New.Selmer.AbsGal`: the absolute Galois group of the CM field `D.E` of the data `D`.
* `New.Data.chosenGroupOrder`: the product, over the chosen places above `D.levelPrime 0` and
  `D.levelPrime 1`, of the orders of the groups `GL (D.r * D.t)` over the residue fields.
* `New.Patching.Isotypic`: a system, that is the space of forms with given Hecke eigenvalues at
  almost all places. `B.Eigensystem L` is the set of systems that contain a nonzero form of level
  `L` over the base data `B`; the base level is `L = ![]`.
* `New.Selmer.normalisedRep`: the twist of a Galois representation by the character
  `normalizingAvatar O`.
* `New.Selmer.IsAuxTwist`: the character is anticyclotomic, its modulus avoids the given places and
  its ramification has bounded valuation.

## Relation to the literature

For a twist with short Selmer groups, an operator of bounded ℓ-adic valuation clears the denominator
of the projection to theta lifts on integral forms orthogonal to the false lifts. The bound counts
local losses, class number, level, odd classes and congruences between the characters; the orders of
the even classes, where Vandiver's conjecture lives, do not enter. Ribet-type bounds, Taylor–Wiles
primes in the residually reducible case and the mass formula case are treated in the following
works. Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's
method for GL2, 2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2,
2026; Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.
-/

namespace New.Selmer

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Filter _root_.GRHReadable.New.Patching _root_.GRHReadable.New.Patching.Isotypic _root_.Real _root_.LinearMap _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.GRHReadable.New.Selmer.IsLiftSetting _root_.NeZero _root_.GRHReadable.New.OddPart _root_.PadicInt _root_.Units

-- Keeps definitional checks from unfolding the finite products.
seal Finset.prod in
/-- Let `typeProjection O c` be the action on forms of the idempotent of the tuple of types `c`,
with range in the image of the element `E` of the group algebra. Let `Z` be stable under it and
under the Hecke polynomial operators `O.heckePolyOnForms`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial
operator at its lift Hecke root `O.liftHeckeRoot`, the value expected of a lift, kills. If at one
split place `w` this operator kills the nonzero isotypic forms in the range of `typeProjection O c`
that lie outside `M`, then `typeProjection O c` takes the component of `y` orthogonal to `Z` into
`M`. -/
lemma typeProjection_sub_starProjection_mem {P : Parameters} {D : Data P} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    {w : FinPlace D.E} {hw : star w ≠ w} {hS : w ∉ O.places.conjClosure}
    (h_kill : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- Let `U` be the part of the range orthogonal to `Z`, and `K` the forms in `U` that the Hecke
  -- polynomial kills, which are false lifts. Then `U ⊓ Kᗮ ≤ M`, and the form lies in `U ⊓ Kᗮ`.
  let U : Submodule ℂ O.FormV := (typeProjection O c).range ⊓ Zᗮ
  let K : Submodule ℂ O.FormV := U ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker
  have hU (u : FinPlace D.E) (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (ξ : ℂ) :
      U ∈ (O.heckePolyOnForms hu hu_off ξ).invtSubmodule :=
    Sublattice.inf_mem (range_typeProjection_mem_invtSubmodule hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hZ_hecke u hu hu_off ξ)
  have hK (u : FinPlace D.E) (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (ξ : ℂ) :
      K ∈ (O.heckePolyOnForms hu hu_off ξ).invtSubmodule := by
    refine Sublattice.inf_mem (hU u hu hu_off ξ) fun v ↦ ?_
    -- The operators at `u` and `w` commute.
    simp +contextual [O.heckePolyOnForms_comm hw]
  have h_inf_le : U ⊓ Kᗮ ≤ M := by
    refine le_of_isotypic_mem (fun u hu hu_off ξ ↦ Sublattice.inf_mem (hU u hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hK u hu hu_off ξ)) ?_
    rintro x v ⟨⟨hv_range, hv_orth⟩, hv_perp⟩ ⟨hx_mem, hx_ne⟩
    -- An isotypic `v` outside `M` would lie in `K`, so be orthogonal to itself.
    by_contra hM
    have hvK : v ∈ K := ⟨⟨hv_range, hv_orth⟩, h_kill x v hv_range ⟨hx_mem, hx_ne⟩ hM⟩
    exact inner_self_ne_zero.2 (ne_zero_of_map hx_ne) (hv_perp v hvK)
  have h_mem_U : typeProjection O c (y - Z.starProjection y) ∈ U :=
    ⟨mem_range_self _ _,
      isSymmetric_typeProjection.orthogonalComplement_mem_invtSubmodule hZ_type (by simp)⟩
  refine h_inf_le ⟨h_mem_U, ?_⟩
  rintro u ⟨⟨hu_range, hu_orth⟩, hu_ker⟩
  -- `typeProjection O c` is symmetric and fixes `u`; both `y` and its projection to `Z` are
  -- orthogonal to the false lifts at `w`, among which is `u`.
  have h_test : y - Z.starProjection y ∈ (O.falseLiftsAt hw hS E Zᗮ)ᗮ :=
    sub_mem (hy w hw hS) (orthogonal_le inf_le_right (by simp))
  have hu_false : u ∈ O.falseLiftsAt hw hS E Zᗮ := ⟨⟨h_le hu_range, hu_ker⟩, hu_orth⟩
  rw [← isSymmetric_typeProjection, typeProjection_eq_self_of_mem_range hu_range, h_test u hu_false]

/-- A lift generator for the bound `sel` on the length of its Selmer group is one for every larger
bound. -/
lemma IsLiftGenerator.mono {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel sel' : ENNReal} {y : O.FormV} (hy : IsLiftGenerator ϑ O E Z sel y) (h_le : sel ≤ sel') :
    IsLiftGenerator ϑ O E Z sel' y := by
  obtain ⟨z, hz, R, V, hR, hμ, γ, s, h_sel⟩ := hy.exists_hasLiftHeckePolynomial
  exact ⟨hy.mem, hy.exists_type, z, hz, R, V, hR, hμ, γ, s, h_sel.mono h_le⟩

/-- A lift (`O.HasLiftHeckePolynomial`: a form whose Hecke polynomials are those of the lift of some
eigenvalues `z`) is an eigenvector of every Hecke polynomial operator, so the span of a set of lifts
is stable under these operators. -/
lemma span_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {S : Set O.FormV} (hS : ∀ y ∈ S, ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z)
    (w : FinPlace D.E) (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ S ∈ (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_le.2 fun y hy ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z := hS y hy
  change O.heckePolyOnForms hw hw_off ξ y ∈ span ℂ S
  rw [O.heckePolyOnForms_eq_smul hw hw_off (hz w hw hw_off) ξ]
  exact smul_mem _ _ (subset_span hy)

/-- Let `v` be a lift generator (`IsLiftGenerator`) for the pair of hermitian spaces `O`: a form in
`Z`, in the range of `typeProjection O c'` for some tuple of types `c'` compatible with the twist
`ϑ` (a lift setting) and with this range in the image of `E`, that lifts Hecke eigenvalues of a
rank-`r` main summand whose twisted Selmer group has length at most `sel`. Then for every `c`,
either `typeProjection O c` kills `v`, or `v` lies in its range and is a nonzero form of some system
`x`, a space of forms with given Hecke eigenvalues. -/
lemma IsLiftGenerator.typeProjection_eq_zero_or_mem_range {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {v : O.FormV} (hv : IsLiftGenerator ϑ O E Z sel v)
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    typeProjection O c v = 0 ∨
      v ∈ (typeProjection O c).range ∧
      ∃ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), IsNonzeroIn v x := by
  classical
  refine or_iff_not_imp_left.2 fun h_ne ↦ ⟨?_, ?_⟩
  · obtain ⟨c', hc', -⟩ := hv.exists_type
    obtain rfl : c = c' := by
      by_contra h_label_ne
      have h_orth : typeProjection O c * typeProjection O c' = 0 := by
        rw [← map_mul, tupleIdem_orthogonal.ortho h_label_ne, map_zero]
      apply h_ne
      rw [← typeProjection_eq_self_of_mem_range hc', ← End.mul_apply, h_orth, LinearMap.zero_apply]
    exact hc'
  · -- Otherwise the line of `v` has no nonzero isotypic form, so it lies in the kernel.
    by_contra h_none
    obtain ⟨z, hz, -⟩ := hv.exists_hasLiftHeckePolynomial
    have h_lifts : ∀ y ∈ ({v} : Set O.FormV), ∃ z : FinPlace D.E → ℕ → ℂ,
      O.HasLiftHeckePolynomial y z := by
      rintro y rfl
      exact ⟨z, hz⟩
    have h_line : span ℂ {v} ≤ (typeProjection O c).ker := by
      refine le_of_isotypic_mem (span_mem_invtSubmodule_heckePolyOnForms h_lifts) ?_
      rintro x y hy ⟨hy_mem, hy_ne⟩
      obtain ⟨a, rfl⟩ : ∃ a : ℂ, a • v = y := mem_span_singleton.1 hy
      rw [map_smul] at hy_mem hy_ne
      obtain ⟨ha, hv_ne⟩ := smul_ne_zero_iff.1 hy_ne
      exact absurd ⟨x, (smul_mem_iff _ ha).1 hy_mem, hv_ne⟩ h_none
    exact h_ne (h_line (mem_span_singleton_self v))

/-- Let `v` be a lift generator (`IsLiftGenerator`): a form in `Z`, of a type forming a lift setting
for `ϑ` whose forms all lie in the image of `E`, that lifts Hecke eigenvalues with a main summand
whose twist has a Selmer group of length at most `sel`. Let `v` be a nonzero form of the system `x`.
Then `x` lifts an `r`-dimensional Galois representation `R` with the properties of a main summand
for weights `wt` (`IsMainSummandLike`): the trace of the normalised representation of `x` is that of
`R` twisted by `ϑ.invAvatar`, the avatar of `ϑ⁻¹`, plus the first `O.rankDiff` powers of the inverse
cyclotomic character (`HasLiftTrace`). For some Galois element `γ` that acts on a lattice in the
twist by the scalar `y`, the Selmer group with divisible coefficients of the twist, with auxiliary
places `ϑ.Q`, has length at most `sel`. -/
lemma IsLiftGenerator.exists_isMainSummandLike {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Nonempty n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v : O.FormV} (hv : IsLiftGenerator ϑ O E Z sel v)
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} (hvx : IsNonzeroIn v x) :
    ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
      IsMainSummandLike (n := r) D O.rankDiff wt R ∧
      HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
      ∃ (γ : AbsGal D) (y : intQpBar ℓ), HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ y sel := by
  obtain ⟨z, hz, R, V, ⟨⟨τ, hR⟩, h_trace⟩, hμ, γ, y, h_sel⟩ := hv.exists_hasLiftHeckePolynomial
  have h_lift : HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) :=
    h_trace hμ hz (isEigenform hvx.mem hvx.ne_zero) (attached_galRep hvx.mem hvx.ne_zero)
  -- `V.rankDiff` and `O.rankDiff` are both `card n - card r` by definition.
  have hR_O : IsMainSummandLike D O.rankDiff τ R := hR
  exact ⟨τ, R, hR_O, h_lift, γ, y, h_sel⟩

/-- Let `w` be a split place such that neither `w` nor its conjugate lies in `O.places`, the places
of the level of the pair `O`, and let `ξ` be any complex number. The Hecke polynomial operator at
`w`, evaluated at `ξ`, preserves the span of the lift generators (`IsLiftGenerator`): the forms in
`Z`, of a type compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of
`E`, that lift Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length
at most `sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} (w : FinPlace D.E) (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈
      (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_mem_invtSubmodule_heckePolyOnForms (fun y hy ↦ ?_) w hw hw_off ξ
  obtain ⟨z, hz, -⟩ := IsLiftGenerator.exists_hasLiftHeckePolynomial hy
  exact ⟨z, hz⟩

/-- For every tuple `c` of types, the action `typeProjection O c` on forms of the idempotent of `c`
preserves the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_typeProjection {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈ (typeProjection O c).invtSubmodule := by
  refine span_le.2 fun v hv ↦ ?_
  change typeProjection O c v ∈ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}
  obtain h_zero | ⟨h_range, -⟩ := IsLiftGenerator.typeProjection_eq_zero_or_mem_range hv c
  · rw [h_zero]
    exact zero_mem _
  · rw [typeProjection_eq_self_of_mem_range h_range]
    exact subset_span hv

/-- Consider the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. It is stable under the Hecke polynomial operators `O.heckePolyOnForms`, at every value `ξ`
and every split place `w` (`star w ≠ w`) such that neither `w` nor its conjugate lies in
`O.places`, the places of the level. It is also stable under `typeProjection O c`, the action on
forms of the idempotent of the tuple of types `c`. -/
lemma span_isLiftGenerator_mem_invtSubmodule {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    (∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈
        (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule) ∧
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈ (typeProjection O c).invtSubmodule :=
  ⟨span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms,
    span_isLiftGenerator_mem_invtSubmodule_typeProjection c⟩

/-- Let the types `c` form a lift setting for the pair `O` and the twist `ϑ`, auxiliary for the bad
places with ramification at most `ram`. Let `Z` be stable under the Hecke polynomials and under
`typeProjection O c`, whose range lies in the image of `E`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that a Hecke polynomial at its lift Hecke root kills.
If every nonzero isotypic form in the range of `typeProjection O c` outside `M` belongs to a weak
lift, then `typeProjection O c (y - Z.starProjection y)` lies in `M`. -/
lemma typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts {P : Parameters}
    {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] (ϑ : D.Twist) {ram : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    (h_weak : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → IsWeakLift O x) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- One Hecke polynomial kills the forms of base level whose systems are weak lifts.
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  obtain ⟨h_aux, -⟩ := hϑ
  obtain ⟨B, h_base⟩ : ∃ B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp)
    D.chosenGroupOrder,
      ∀ v ∈ (typeProjection O c).range, v.toSmoothForm ∈ B.formsOfLevel ![] := by
    obtain ⟨_, B, h_base, -⟩ := exists_baseLevel hc h_aux
    exact ⟨B, h_base⟩
  obtain ⟨w, hw, hS, h_kill⟩ := exists_heckePolyOnForms_eq_zero B
  exact typeProjection_sub_starProjection_mem hZ_hecke hZ_type h_le hy fun x v hv hx hM ↦
    h_kill x v ⟨hx.mem, h_base v hv⟩ hx.ne_zero (h_weak x v hv hx hM)

/-- A form is integral at the place of `ℂ_ℓ` given by `ιℓ` (gauge at most `1` everywhere) if and
only if its algebraic form has `ℓ`-integral coordinates at the points integral above `ℓ`. -/
lemma mem_integralForms_ofIso_iff {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {y : O.FormV} :
    y ∈ integralForms (PadicPlace.ofIso ιℓ) ↔ y.toSmoothForm ∈ BaseLevel.ellIntegralForms := by
  constructor
  · intro hy g hg
    -- `using!` reads the value `y g` as the value of the algebraic form of `y`
    simpa [PadicPlace.ιₚ_ofIso]
      using! (weylGauge_le_one_iff (ι := PadicPlace.ofIso ιℓ) (y g) hg).1 (hy g)
  · intro hy
    refine weylGauge_le_one_of_integralAbove (ι := PadicPlace.ofIso ιℓ) _ fun g hg ↦ ?_
    simpa [PadicPlace.ιₚ_ofIso] using! hy g hg

/-- Let `v₀` be a lift generator for the bound `sel` on the Selmer length, and a nonzero form
(`IsNonzeroIn`) of the system `x₀`. Every system `x` that contains a nonzero lift generator, with no
bound on the Selmer length, lifts a row `R` (`IsMainSummandLike`) with a twisted lattice
(`HasTwistedLattice`): the trace of the normalised representation of `x` is that of `R` twisted by
`ϑ.invAvatar`, the avatar of `ϑ⁻¹`, plus the powers `e < O.rankDiff` of the inverse cyclotomic
character, some Galois element acts on a lattice in this twist by a scalar, and for `x = x₀` the
Selmer group with divisible coefficients of the twist can be taken of length at most `sel`. -/
lemma IsLiftGenerator.exists_isMainSummandLike_hasTwistedLattice {P : Parameters} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] [Nonempty n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v₀ v : O.FormV}
    {x₀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (hv₀ : IsLiftGenerator ϑ O E Z sel v₀) (hx₀ : IsNonzeroIn v₀ x₀)
    (hv : IsLiftGenerator ϑ O E Z ⊤ v) (hx : IsNonzeroIn v x) :
    ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
      IsMainSummandLike (n := r) D O.rankDiff wt R ∧
      HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
      ∃ (γ : AbsGal D) (y : intQpBar ℓ), HasTwistedLattice ϑ.invAvatar R γ y ∧
        (x = x₀ → HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ y sel) := by
  by_cases h_eq : x = x₀
  · subst h_eq
    obtain ⟨τ, R, hR, h_trace, γ, y, h_sel⟩ := hv₀.exists_isMainSummandLike hx₀
    exact ⟨τ, R, hR, h_trace, γ, y, h_sel.hasTwistedLattice, fun _ ↦ h_sel⟩
  · obtain ⟨τ, R, hR, h_trace, γ, y, h_sel⟩ := hv.exists_isMainSummandLike hx
    exact ⟨τ, R, hR, h_trace, γ, y, h_sel.hasTwistedLattice, fun h ↦ absurd h h_eq⟩

/-- At each system `x`, `B.diagOp s' ∘ toSmoothForm ∘ typeProjection O c` multiplies a form of `x`
in the range of `typeProjection O c` by `ιℓ.symm (s' x)`. -/
lemma diagOp_toSmoothForm_typeProjection {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {B : BaseLevel (stdSpace D.E n) (O.columnCount,
      O.detExp) D.chosenGroupOrder}
    {J : Type} [Finite J] {L : J → FinPlace D.E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (s' : B.Eigensystem L → PadicAlgCl ℓ) (x : B.Eigensystem L) {v : O.FormV}
    (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x.val) :
    B.diagOp s' (typeProjection O c v).toSmoothForm = ιℓ.symm (s' x) • v.toSmoothForm := by
  rw [typeProjection_eq_self_of_mem_range hv]
  exact B.diagOp_apply s' x hx.mem

/-- Let `L` be a family of places and `s` a function on `B.Eigensystem L`, the systems that contain
a nonzero form of level `L` over the base data `B`; the operator `B.diagOp s` scales each such
system `x` by `ιℓ.symm (s x)`. Let the forms of type `c`, the range of `typeProjection O c`, have
base level, and let `s` vanish at every system that contains a nonzero lift generator of `Z` for the
twist `ϑ`. Then `B.diagOp s` kills the component `typeProjection O c z` of type `c` of every form
`z` in the span of these lift generators. -/
lemma diagOp_typeProjection_eq_zero_of_mem_span {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder}
    {J : Type} [Finite J] {L : J → FinPlace D.E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (h_base : ∀ y ∈ (typeProjection O c).range, y.toSmoothForm ∈ B.formsOfLevel ![])
    {s : B.Eigensystem L → PadicAlgCl ℓ}
    (hs : ∀ x : B.Eigensystem L,
      (∃ v : O.FormV, IsLiftGenerator ϑ O E Z sel v ∧ IsNonzeroIn v x.val) → s x = 0)
    {z : O.FormV} (hz : z ∈ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) :
    B.diagOp s (typeProjection O c z).toSmoothForm = 0 := by
  have h_ker : span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ≤
      (B.diagOp s ∘ₗ toSmoothForm ∘ₗ typeProjection O c).ker := by
    refine span_le.2 fun v hv ↦ mem_ker.2 ?_
    rcases IsLiftGenerator.typeProjection_eq_zero_or_mem_range hv c with h_zero | ⟨hvc, x, hvx⟩
    · simp [h_zero]
    · let x' : B.Eigensystem L :=
        ⟨x, v.toSmoothForm, ⟨hvx.mem, B.formsOfLevel_base_le L (h_base v hvc)⟩, hvx.ne_zero⟩
      simp [diagOp_toSmoothForm_typeProjection s x' hvc hvx, hs x' ⟨v, hv, hvx⟩]
  exact mem_ker.1 (h_ker hz)

/-- An operator for one lift generator. Let `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`Z` be spanned by lift generators for the bound `⊤`, and let `v₀ ≠ 0` be one for the finite `sel`.
Then a linear map `G` from the forms `O.FormV` to their algebraic forms has every lift generator as
an eigenvector, with an eigenvalue at `v₀` of `ℓ`-adic valuation at most
`liftValuationBound ℓ O ram sel`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`. Let `y` be integral at `ιℓ` and orthogonal to the false lifts: the forms
in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`
kills. Then every form whose algebraic form is `G` of the projection of `y` to `Z` is integral at
`ιℓ`. -/
lemma exists_linearMap_eq_smul_mem_integralForms {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y})
    {v₀ : O.FormV} (hv₀ : IsLiftGenerator ϑ O E Z sel v₀) (hv₀_ne : v₀ ≠ 0) :
    ∃ G : O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp),
      (∀ v : O.FormV, IsLiftGenerator ϑ O E Z ⊤ v → ∃ μ : ℂ, G v = μ • v.toSmoothForm) ∧
      (∀ μ : ℂ, G v₀ = μ • v₀.toSmoothForm →
        ellVal (ℓ := ℓ) (ιℓ μ) ≤ liftValuationBound ℓ O ram sel) ∧
      ∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        ∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) →
          w ∈ integralForms (PadicPlace.ofIso ιℓ) := by
  -- For a type `c` of `v₀`, `G` is `D.chosenGroupOrder ^ 2` times
  -- `B.diagOp s ∘ toSmoothForm ∘ typeProjection O c`, with `s` from
  -- `exists_ellVal_le_and_diagOp_mem_ellIntegralForms`.
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y} with hA
  have hZ : span ℂ A = Z := span_eq_of_le _ (fun y hy ↦ IsLiftGenerator.mem hy) h_span
  let 𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) :=
    {x | ∃ v ∈ A, IsNonzeroIn v x}
  choose c hv₀c hc h_le using hv₀.exists_type
  have h_system : ∃ x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
    IsNonzeroIn v₀ x₀ := by
    have h_ne : typeProjection O c v₀ ≠ 0 :=
      (typeProjection_eq_self_of_mem_range hv₀c).trans_ne hv₀_ne
    obtain ⟨-, h_system⟩ := (hv₀.typeProjection_eq_zero_or_mem_range c).resolve_left h_ne
    exact h_system
  choose x₀ hx₀ using h_system
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  choose _ B h_base h_int h_col h_quad using exists_baseLevel hc hϑ.1
  have hx₀_mem : x₀ ∈ 𝓧 := ⟨v₀, hv₀.mono le_top, hx₀⟩
  have hx₀_base : x₀ ∈ B.Eigensystem ![] :=
    ⟨v₀.toSmoothForm, ⟨hx₀.mem, h_base v₀ hv₀c⟩, hx₀.ne_zero⟩
  choose J _ L s h_val h_op using exists_ellVal_le_and_diagOp_mem_ellIntegralForms hc hϑ (𝓧 := 𝓧)
    (x₀ := x₀)
    (fun x ⟨v, hv, hvx⟩ ↦ hv₀.exists_isMainSummandLike_hasTwistedLattice hx₀ hv hvx)
    h_sel_ne_top B h_col h_quad hx₀_mem hx₀_base
  -- `G s'` multiplies a form of type `c` at the system `x` by `s'` at `sys x`.
  let sys {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} {v : O.FormV}
      (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x) : B.Eigensystem L :=
    ⟨x, v.toSmoothForm, ⟨hx.mem, B.formsOfLevel_base_le L (h_base v hv)⟩, hx.ne_zero⟩
  let G (s' : B.Eigensystem L → PadicAlgCl ℓ) :
      O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp) :=
    B.diagOp s' ∘ₗ toSmoothForm ∘ₗ typeProjection O c
  obtain ⟨hT, hZc⟩ :=
    span_isLiftGenerator_mem_invtSubmodule (ϑ := ϑ) (E := E) (Z := Z) (sel := ⊤) c
  rw [← hA, hZ] at hT hZc
  refine ⟨(D.chosenGroupOrder : ℂ) ^ 2 • G s, fun v hv ↦ ?_, fun μ hμ ↦ ?_,
    fun y hy_int hy w hw_eq ↦ ?_⟩
  · rcases hv.typeProjection_eq_zero_or_mem_range c with h_zero | ⟨hvc, x, hvx⟩
    · exact ⟨0, by simp [G, h_zero]⟩
    · exact ⟨(D.chosenGroupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hvc hvx)),
        by simp [G, diagOp_toSmoothForm_typeProjection s (sys hvc hvx) hvc hvx, smul_smul]⟩
  · -- the eigenvalue at `v₀` is `D.chosenGroupOrder ^ 2` times the value of `s` at `x₀`
    have h_eq : μ = (D.chosenGroupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hv₀c hx₀)) := by
      refine smul_left_injective ℂ hx₀.ne_zero (hμ.symm.trans ?_)
      simp [G, diagOp_toSmoothForm_typeProjection s (sys hv₀c hx₀) hv₀c hx₀, smul_smul]
    rw [h_eq, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
    exact h_val (sys hv₀c hx₀) rfl
  -- The component of type `c` of the projection of `y` is supported on `𝓧`.
  have h_supp (s' : B.Eigensystem L → PadicAlgCl ℓ)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s' x = 0) : G s' (Z.starProjection y) = 0 :=
    diagOp_typeProjection_eq_zero_of_mem_span h_base hs' (h_span (Z.starProjection_apply_mem y))
  -- It agrees with the component of type `c` of `y` at the weak lifts.
  have h_agree (s' : B.Eigensystem L → PadicAlgCl ℓ)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s' x = 0) :
      G s' y = G s' (Z.starProjection y) := by
    refine (LinearMap.sub_mem_ker_iff (f := G s')).1
      (typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts ϑ hϑ hc
      (M := (B.diagOp s' ∘ₗ toSmoothForm).ker) hT hZc h_le hy fun x v hv hx h_notMem ↦ ?_)
    by_contra h_notWeak
    have h_zero : s' (sys hv hx) = 0 :=
      hs' (sys hv hx) ⟨v.toSmoothForm, ⟨hx.mem, h_base v hv⟩, hx.ne_zero⟩ h_notWeak
    exact h_notMem (by simp [B.diagOp_apply s' (sys hv hx) hx.mem, h_zero])
  have h_ell : D.chosenGroupOrder • D.chosenGroupOrder • G s (Z.starProjection y) ∈
      BaseLevel.ellIntegralForms :=
    h_op _ (h_base _ ⟨y, rfl⟩) (h_int y (mem_integralForms_ofIso_iff.1 hy_int)) _
      (h_base _ ⟨Z.starProjection y, rfl⟩) h_supp h_agree
  rw [mem_integralForms_ofIso_iff, hw_eq]
  simpa [sq, mul_smul, Nat.cast_smul_eq_nsmul ℂ] using h_ell

/-- An operator on `Z` that is diagonal in a basis of lifts (`O.HasLiftHeckePolynomial`: Hecke
eigenforms that lift some system `z`) preserves the eigenspaces of the Hecke polynomials. -/
lemma preservesHeckeEigenspaces_toLin_diagonal {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {Z : Submodule ℂ O.FormV} {m : ℕ} (b : Basis (Fin m) ℂ Z)
    (hb : ∀ k : Fin m, ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial (b k : O.FormV) z)
      (μ : Fin m → ℂ) :
    PreservesHeckeEigenspaces (Matrix.toLin b b (Matrix.diagonal μ)) := by
  intro w hw hw_off ξ a z hz
  -- On `Z` the Hecke polynomial is diagonal in `b` as well, and diagonal operators commute.
  have h_eig (k : Fin m) : ∃ e : ℂ, O.heckePolyOnForms hw hw_off ξ (b k) = e • (b k : O.FormV) := by
    obtain ⟨z_k, hz_k⟩ := hb k
    exact ⟨_, O.heckePolyOnForms_eq_smul hw hw_off (hz_k w hw hw_off) ξ⟩
  choose e he using h_eig
  let T : Module.End ℂ Z := Matrix.toLin b b (Matrix.diagonal e)
  have h_lin : O.heckePolyOnForms hw hw_off ξ ∘ₗ Z.subtype = Z.subtype ∘ₗ T :=
    b.ext fun k ↦ by simp [T, Matrix.diagonal, he]
  have hT (z' : Z) : O.heckePolyOnForms hw hw_off ξ z' = T z' := LinearMap.congr_fun h_lin z'
  have h_comm :
      T * Matrix.toLin b b (Matrix.diagonal μ) = Matrix.toLin b b (Matrix.diagonal μ) * T :=
    b.ext fun k ↦ by simp [T, Matrix.diagonal, smul_smul, mul_comm]
  have hTz : T z = a • z := Subtype.ext ((hT z).symm.trans hz)
  rw [hT, ← Module.End.mul_apply, h_comm, Module.End.mul_apply, hTz, map_smul, Submodule.coe_smul]

/-- Bound for denominators. Let the twist `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`sel` be finite, and let `Z` be spanned by lift generators: forms in `Z`, of a type compatible with
`ϑ` (a lift setting) inside the image of the group-algebra element `E`, that lift Hecke eigenvalues
with main summands whose twisted Selmer groups with divisible coefficients have length at most
`sel`. Then an operator `Λ` on `Z` preserves the eigenspaces of the Hecke polynomials at the split
places off `O.places.conjClosure`, has eigenvalues of valuation at most
`liftValuationBound ℓ O ram sel`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`, and takes to forms integral at `ιℓ` the projections to `Z` of forms
integral at `ιℓ` and orthogonal to the false lifts, which are the forms in `Zᗮ` and the image of `E`
that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`, the value expected of a lift,
kills. Here `ιℓ` is the fixed isomorphism from `ℂ` to the algebraic closure of `ℚ_ℓ`. -/
theorem exists_operator_ellVal_le_liftValuationBound {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) :
    ∃ Λ : Module.End ℂ Z,
      PreservesHeckeEigenspaces Λ ∧
      (∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal (ℓ := ℓ) (ιℓ μ) ≤ liftValuationBound ℓ O ram sel) ∧
      ∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ) := by
  -- Choose a basis `b` of `Z` among the lift generators. The operators of
  -- `exists_linearMap_eq_smul_mem_integralForms` for the basis vectors, moved to `Z`, are diagonal
  -- in `b`, and one integral combination of them serves all basis vectors at once
  -- (`exists_diagonal_mem_norm_ge`).
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}
  let ι : Type := Fin (finrank ℂ (span ℂ A))
  obtain ⟨ω, hωA, hω_span, h_indep⟩ : ∃ ω : ι → O.FormV, (∀ k : ι, ω k ∈ A) ∧
      span ℂ (Set.range ω) = span ℂ A ∧ LinearIndependent ℂ ω :=
    exists_fun_fin_finrank_span_eq ℂ A
  have h_eq : span ℂ (Set.range ω) = Z :=
    hω_span.trans (span_eq_of_le _ (fun y hy ↦ IsLiftGenerator.mem hy) h_span)
  let b : Basis ι ℂ Z := (Basis.span h_indep).map (LinearEquiv.ofEq _ _ h_eq)
  have hb (k : ι) : (b k : O.FormV) = ω k := by simp [b, Basis.span_apply]
  have h_span_top : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y} :=
    h_span.trans (span_mono fun y hy ↦ IsLiftGenerator.mono hy le_top)
  choose G hG_eig hG_bound hG_int using fun k : ι ↦
    exists_linearMap_eq_smul_mem_integralForms ϑ hϑ h_sel_ne_top h_span_top (hωA k)
      (h_indep.ne_zero k)
  have h_eigenvalue (k p : ι) : ∃ μ : ℂ, G k (ω p) = μ • (ω p).toSmoothForm :=
    hG_eig k (ω p) (IsLiftGenerator.mono (hωA p) le_top)
  choose eig h_eig using h_eigenvalue
  let Good : Set (Module.End ℂ Z) := {Λ | ∀ y : O.FormV,
    y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
      (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)}
  have h_good (k : ι) : Matrix.toLin b b (Matrix.diagonal (eig k)) ∈ Good := by
    intro y hy_int hy
    -- both sides are linear in the vector of `Z` and agree on the basis `b`
    have h_lin : (toSmoothForm : O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp)) ∘ₗ
        Z.subtype ∘ₗ Matrix.toLin b b (Matrix.diagonal (eig k)) = G k ∘ₗ Z.subtype :=
      b.ext fun p ↦ by simp [Matrix.diagonal, hb, h_eig]
    exact hG_int k y hy_int hy _ (LinearMap.congr_fun h_lin (Z.orthogonalProjectionOnto y))
  have h_comb (G' : ι → Module.End ℂ Z) (d : ι → PadicAlgCl ℓ) (hG' : ∀ p : ι, G' p ∈ Good)
      (hd : ∀ p : ι, ‖d p‖ ≤ 1) : ∑ p : ι, ιℓ.symm (d p) • G' p ∈ Good := by
    intro y hy_int hy
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    have h_nnnorm (p : ι) : ‖d p‖₊ ≤ 1 := hd p
    exact sum_mem fun p _ ↦
      (integralForms _).smul_mem ⟨ιℓ.symm (d p), by simpa [PadicPlace.ιₚ_ofIso] using h_nnnorm p⟩
        (hG' p y hy_int hy)
  obtain ⟨μ, hμ_good, hμ_ge⟩ : ∃ μ : ι → ℂ, Matrix.toLin b b (Matrix.diagonal μ) ∈ Good ∧
      ∀ k : ι, ‖ιℓ (eig k k)‖ ≤ ‖ιℓ (μ k)‖ :=
    exists_diagonal_mem_norm_ge b h_comb eig h_good
  refine ⟨Matrix.toLin b b (Matrix.diagonal μ), ?_, fun ν hν ↦ ?_, hμ_good⟩
  · refine preservesHeckeEigenspaces_toLin_diagonal b (fun k ↦ ?_) μ
    obtain ⟨z, hz, -⟩ := IsLiftGenerator.exists_hasLiftHeckePolynomial (hωA k)
    exact ⟨z, by rwa [hb]⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ι, μ k = ν := (hasEigenvalue_toLin_diagonal_iff μ b).1 hν
    calc ellVal (ιℓ (μ k)) ≤ ellVal (ιℓ (eig k k)) := ellVal_le_ellVal (hμ_ge k)
      _ ≤ liftValuationBound ℓ O ram sel := hG_bound k (eig k k) (h_eig k k)

/-- If `N * ιℓ μ` has `ℓ`-adic valuation at most `B` for every eigenvalue `μ` of `Λ`, then the
determinant of `N • Λ` has `ℓ`-adic norm at least `exp (-(finrank ℂ Z * (B * log ℓ)))`. -/
lemma exp_le_norm_det_smul_of_ellVal_le {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (N : ℕ) (Λ : Module.End ℂ Z) (B : NNReal)
    (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal ((N : PadicAlgCl ℓ) * ιℓ μ) ≤ B) :
    exp (-(finrank ℂ Z * (B * log ℓ))) ≤ ‖ιℓ (LinearMap.det ((N : ℂ) • Λ))‖ := by
  -- The determinant is the product of the eigenvalues, each of norm at least `ε = ℓ ^ (-B)`.
  let ε : NNReal := ⟨exp (-(B * log ℓ)), (exp_pos _).le⟩
  have h_rpow : exp (-(B * log ℓ)) = (ℓ : ℝ) ^ (-(B : ℝ)) := by
    simp [rpow_def_of_pos, NeZero.pos, mul_comm]
  have h_eig' (μ : ℂ) (hμ : Λ.HasEigenvalue μ) : ε ≤ ‖(N : PadicAlgCl ℓ) * ιℓ μ‖₊ := by
    change exp (-(B * log ℓ)) ≤ ‖(N : PadicAlgCl ℓ) * ιℓ μ‖
    rw [h_rpow]
    exact ellVal_le_iff.1 (h_eig μ hμ)
  have h_pow : exp (-(finrank ℂ Z * (B * log ℓ))) = exp (-(B * log ℓ)) ^ finrank ℂ Z := by
    rw [← exp_nat_mul, mul_neg]
  rw [h_pow, LinearMap.det_smul, map_mul, map_pow, map_natCast]
  exact_mod_cast pow_finrank_le_nnnorm_det Λ _ h_eig'

/-- The operator form of the bound for denominators with the clearing bound. Let the twist `ϑ` have
ramification at most `twistError ℓ D`, the small number `(4 f + 3) r v_ℓ(N) + 2 ^ (-ℓ)` with
`N = D.chosenGroupOrder`, with respect to the places above `ℓ` and the level (`badPlaces D ℓ`), and
let `Z` be spanned by lift generators (`IsLiftGenerator`): forms in `Z` of suitable type that lift
Hecke eigenvalues with main summands whose twisted Selmer groups have length at most
`twistError ℓ D`. Then some operator `Λ` on `Z` has a determinant of `ℓ`-adic norm at least
`exp (-(finrank ℂ Z * (card r * (β * log ℓ))))`, where `β = clearingBound D ℓ` adds the local
losses, error terms and `v_ℓ(N)`. It takes the projection to `Z` of every form `y'` integral at `ιℓ`
and orthogonal to the false lifts to a form integral at `ιℓ`, whose pairings with the forms integral
at all places above `ℓ` are integral. -/
theorem exists_operator_det_clearingBound {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] (ϑ : D.Twist) (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}) :
    ∃ Λ : Module.End ℂ Z,
      exp (-(finrank ℂ Z * (card r * (clearingBound D ℓ * log ℓ)))) ≤ ‖ιℓ (LinearMap.det Λ)‖ ∧
      (∀ y' : O.FormV, y' ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y'
        →
        (Λ (Z.orthogonalProjectionOnto y') : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)) ∧
      ∀ y y' : O.FormV, (∀ j : PadicPlace ℓ, y ∈ integralForms j) →
        y' ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y' →
        ‖ιℓ (inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 := by
  -- If no generator is nonzero, then `Z = ⊥` and the identity serves. Otherwise some generator
  -- exists; its lift-setting type bounds the rank and the automorphism groups, and
  -- `D.chosenGroupOrder • Λ` serves, with `Λ` of `exists_operator_ellVal_le_liftValuationBound`.
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}
  by_cases! h_gen : ∀ v ∈ A, v = 0
  · have h_bot : Z ≤ ⊥ := h_span.trans (span_eq_bot.2 h_gen).le
    have h_rank : finrank ℂ Z = 0 := Submodule.finrank_eq_zero.2 (eq_bot_iff.2 h_bot)
    have h_zero (z : Z) : (z : O.FormV) = 0 := (mem_bot ℂ).1 (h_bot z.prop)
    refine ⟨1, by simp [h_rank], fun y' _ _ ↦ ?_, fun y y' _ _ _ ↦ ?_⟩
    · rw [h_zero]
      exact zero_mem _
    · rw [h_zero, inner_zero_right, map_zero, norm_zero]
      exact zero_le_one
  obtain ⟨v, hv, -⟩ := h_gen
  obtain ⟨c, -, hc, -⟩ := IsLiftGenerator.exists_type hv
  have h_rank_pos : 1 ≤ card r := hc.odd.1.pos
  obtain ⟨h_r_le, h_rankDiff_le⟩ := hc.rank_le
  have h_budget : liftValuationBound ℓ O (twistError ℓ D) (twistError ℓ D) +
      padicValNat ℓ D.chosenGroupOrder ≤ card r * clearingBound D ℓ :=
    add_denominatorError_le_mul_clearingBound ⟨h_rank_pos, h_r_le⟩ h_rankDiff_le le_rfl le_rfl
  obtain ⟨Λ, -, h_eig, h_int⟩ :=
    exists_operator_ellVal_le_liftValuationBound ϑ hϑ ENNReal.coe_ne_top h_span
  refine ⟨(D.chosenGroupOrder : ℂ) • Λ, ?_, fun y' hy' hy'_test ↦ ?_, fun y y' hy hy' hy'_test ↦ ?_⟩
  · -- the determinant is the product of the eigenvalues, each of valuation at most
    -- `card r * clearingBound D ℓ`
    have h_val (μ : ℂ) (hμ : Λ.HasEigenvalue μ) :
        ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) * ιℓ μ) ≤ card r * clearingBound D ℓ := by
      grw [ellVal_mul_le, ellVal_natCast (NeZero.ne _), h_eig μ hμ, add_comm]
      exact h_budget
    calc exp (-(finrank ℂ Z * (card r * (clearingBound D ℓ * log ℓ))))
        = exp (-(finrank ℂ Z * (((card r * clearingBound D ℓ : NNReal) : ℝ) * log ℓ))) := by
          push_cast
          ring_nf
      _ ≤ ‖ιℓ (LinearMap.det ((D.chosenGroupOrder : ℂ) • Λ))‖ :=
          exp_le_norm_det_smul_of_ellVal_le _ Λ _ h_val
  · -- an integer multiple of an integral form is integral
    rw [LinearMap.smul_apply, Submodule.coe_smul, Nat.cast_smul_eq_nsmul ℂ]
    exact nsmul_mem (h_int y' hy' hy'_test) _
  · -- with the factor `D.chosenGroupOrder` the pairing is integral
    have h_pair : ‖(PadicPlace.ofIso ιℓ).ιₚ
        (D.chosenGroupOrder • inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 :=
      y.norm_nsmul_inner_le_one _ (PadicPlace.ofIso ιℓ)
        (D.card_classAut_dvd_chosenGroupOrder hc.card_le levelOf_le_stdLevel) (hy _)
        (h_int y' hy' hy'_test)
    rw [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right_eq_smul,
      Nat.cast_smul_eq_nsmul ℂ]
    simpa [PadicPlace.ιₚ_ofIso, ← PadicComplex.norm_extends ℓ D.chosenGroupOrder] using h_pair

/-- Denominators for a good twist. Let `ι.ιℓ` be the isomorphism from `ℂ` to the algebraic closure
of `ℚ_ℓ` that `ι` chooses, and `ψ = ϑ.invAvatar` the `ℓ`-adic avatar of `ϑ⁻¹` for it. Let
`β = clearingBound D ℓ`, the sum of the local losses, the error terms and the valuation of
`D.chosenGroupOrder`; the small number `twistError ℓ D` is one of these terms. Assume: (i) the set
`ϑ.Q` is auxiliary for `ψ` and the places above `ℓ` and the level (`badPlaces D ℓ`), with
ramification at most `twistError ℓ D` (`IsAuxTwist`); (ii) `Z` is spanned by lift generators
(`IsLiftGenerator`): vectors of `Z` of a type `c` that forms a lift setting inside the image of `E`,
each lifting Hecke eigenvalues `z` with a main summand `R` for some pair `V` with
`O.u1Char = V.u1Char * ϑ.toAutChar`, where the Selmer group of `ψ R` with divisible coefficients has
length at most `twistError ℓ D`. Then `DenominatorLe` holds for `E` and `Z` with exponent `β log ℓ`:
some operator on `Z` with determinant of `ℓ`-adic norm at least
`exp (-(finrank ℂ Z * (card r * (β * log ℓ))))` takes the projection to `Z` of each form integral at
`ι.ιℓ` and orthogonal to the false lifts to a form that is integral at `ι.ιℓ` and has integral
pairings with the forms integral at all places above `ℓ`. -/
theorem denominatorLe_clearingBound_oai {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) (ϑ : D.Twist)
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}) :
    DenominatorLe ι.ιℓ O E Z (clearingBound D ℓ * log ℓ) := by
  obtain ⟨Λ, h_det, h_int, h_pair⟩ := exists_operator_det_clearingBound ϑ hϑ h_span
  refine ⟨Λ, h_det, fun y hy hy_test ↦ ⟨?_, fun y' hy' ↦ ?_⟩⟩
  · exact h_int y hy hy_test
  · exact h_pair y' y hy' hy hy_test

end New.Selmer
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.denominatorLe_clearingBound_oai := @GRHReadable.New.Selmer.denominatorLe_clearingBound_oai
