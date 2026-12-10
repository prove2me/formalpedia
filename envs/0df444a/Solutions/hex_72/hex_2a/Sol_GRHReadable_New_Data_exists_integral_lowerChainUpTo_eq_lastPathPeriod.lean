-- Prove2me | solution 1 for GRHReadable.New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:16:31.032134+00:00
-- url     : https://prove2.me/submissions/c4157683-1d27-4142-a65a-6c30361958e4

import Mathlib
import Definitions.hex_89.hex_e5.Def_GRHReadableT187
import Theorems.hex_06.hex_58.Thm_GRHReadable_New_Data_exists_isFlatRestriction_range_eq_top
import Theorems.hex_af.hex_9a.Thm_GRHReadable_New_Data_exists_transfersPeriods_first_last

section
-- module Solutions.GRHReadable.Lib.General.Groups.CharacterTheory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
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

/-- Fubini: the average over a product is the iterated average. -/
lemma finMean_prod (f : α × β → ℂ) :
    finMean f = finMean fun x : α ↦ finMean fun y : β ↦ f (x, y) := by
  simp only [finMean_eq, sum_prod_type, card_prod, Nat.cast_mul, ← sum_div, div_div, mul_comm]

/-- Let `p : α →+ β` be a surjective homomorphism of finite additive groups. Then the mean of
`f ∘ p` over `α` equals the mean of `f` over `β`. -/
lemma finMean_comp_surjective [AddGroup α] [AddGroup β] (p : α →+ β) (hp : Function.Surjective p)
    (f : β → ℂ) : finMean (fun x : α ↦ f (p x)) = finMean f := by
  -- `α` is in bijection with `β × ker p`, and `p` becomes the first projection
  let e : α ≃ β × p.ker :=
    (Equiv.sigmaFiberEquiv p).symm.trans (.sigmaEquivProdOfEquiv (p.fiberEquivKerOfSurjective hp))
  calc
    _ = finMean fun x : β × p.ker ↦ f x.1 := (finMean_equiv e fun _ ↦ rfl).symm
    _ = finMean f := by simp_rw [finMean_prod, finMean_const]

end Average

/-!
## Characters and the algebra of virtual characters

* `New.IsChar.exists_sum_addChar_zpowers`: on a cyclic subgroup a character is a sum of linear
  characters; hence `New.IsChar.apply_inv`, `New.IsChar.isIntegral`, `New.IsChar.norm_apply_le` and
  `New.IsChar.star`.
-/

/-!
## Central projections of group algebras and their tensor products

* `New.piTensorElem`: the tensor product ⊗ x_i in ℂ[∏ G_i] of elements x_i of ℂ[G_i], for a finite
  index type ι. If every x_i is a central idempotent, so is ⊗ x_i
  (`New.IsCentralProj.piTensorElem`).
* `New.piTensorElem_apply_eq_zero`, `New.piTensorElem_mul_eq_zero`: a tensor product kills a vector,
  or another tensor product, as soon as one factor does.
-/

/-!
## Irreducibility criteria and expansion of class functions

* `New.sum_mul_trace_block_eq_card_mul`, `New.classInner_eq_sum_of_eq_sum`: the trace computation
  behind the expansion of a class function in the block characters, and Parseval's identity.
* `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff`: `∑ g, conj (χ g) • g` acts as zero in `ρ` iff
  `χ` is orthogonal to the character of `ρ`. `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero` is a
  sufficient condition for `∑ g, χ (i g * s) • g` to act as zero, `i` a group homomorphism.
-/

end New

/-! ## Integrality of central projections -/

/-! ## Central projections as orthogonal projections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelDecay
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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
-- module Solutions.GRHReadable.Lib.Weil.Seesaw
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `k d` on `S` to forms of type `k' d`
on `T`, and its transposed lift takes forms of type `k' (!d)` on `T` to forms of type `k (!d)` on
`S`. -/
theorem IsEdgeFamily.isArrow_modDatum (hP : IsEdgeFamily a k k' d P) {i : I} :
    IsArrow (pairThetaKer S T (a i n) (a i n')) (k d) (k' d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) ∧
    IsArrow (pairThetaKer S T (a i n) (a i n')).swap (k' !d) (k !d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  ⟨hP.isArrow_lift S T Ψ i, hP.isArrow_swap S T Ψ i⟩

end New.Exchange

/-! ## Periods of two forms and the seesaw between lift and transposed lift -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.GridPaths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Monotone paths through two square grids, and their turns

The combinatorics of the paths along which forms are moved through the two grids of unitary groups,
the grid of the `Y^i_j` and the grid of the `Ỹ^i_j`. Here only the indices occur.

A path goes from `(m, 0)` to `(0, m)` by steps up (`j` grows) or left (`i` falls) and meets the
diagonal once, at some `(l, l)`. Its first half lies in the grid of the `Ỹ` and its second half in
that of the `Y`. Both halves are recorded in one shape, as paths from `(0, m)` to `(l, l)` by steps
down or right. The half in the grid of the `Y` is read backwards, the way conjugate forms move. The
half in the grid of the `Ỹ` is read forwards, the way forms move, with the two indices exchanged: a
step left is recorded as a step down, and a step up as a step right.

## Main definitions and results

* `New.GridPath`: a monotone path in one grid. `New.TwoGridPath`: a path through both grids, given
  by two halves that meet on the diagonal.
* `New.TwoGridPath.Turn`: a turn replaces a node `(i, j)` by `(i + 1, j + 1)`.
* `New.TwoGridPath.exists_turn`: every path but the last can be turned.
* `New.TwoGridPath.turn_induction`: induction backwards along turns, one at each `(i, j)` with
  `i, j < m`, from the last path to the first.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset

namespace GridPath

variable {a₀ b₀ a b a' b' m : ℕ}

lemma column_self : column (le_refl m) = nil := by
  rw [column, Nat.decreasingInduction_self]

/-- The path down the first column from `(0, m)` to `(0, b)`, for `b < m`, is the one to
`(0, b + 1)` followed by a step down. -/
lemma column_of_lt (hb : b < m) : column hb.le = (column hb).down := by
  rw [column, column, Nat.decreasingInduction_succ_left (smn := hb)]

end GridPath

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.AuxiliaryPair
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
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

/-!
## Residue rings and level indices for the modulus of level places

`X.levelModulus 1` is the product of the places of `X : New.LevelPlaces E`; we consider its quotient
ring.
-/

namespace New.LevelPlaces

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype

variable {N : Type} [Fintype N] [DecidableEq N] {E : Type} [Field E] [CMType E]

variable (N)

/-- Let `R` be the residue ring of `X.levelModulus 1`, the modulus M·Q, where M and Q are the
products of the chosen places and of the places of the twist of X. Then the order of `GL N R` is the
level index `stdLevelIndex (levelOf X.placeAt ⊥)`, with ⊥ the trivial subgroup. -/
lemma card_GL_levelModulus (X : LevelPlaces E) :
    card (GL N (X.levelModulus 1).ResidueRing) = stdLevelIndex (levelOf (n := N) X.placeAt ⊥) := by
  -- The level is the kernel of reduction modulo `X.levelModulus 1`, the preimage of the trivial
  -- subgroup of `GL N ResidueRing`; its index is that of the trivial subgroup.
  have h_level : levelOf (n := N) X.placeAt ⊥ = (X.levelModulus 1).levelOfSubgroup ⊥ := by
    rw [levelOf, MonoidHom.comap_bot, ← ker_reductionGL_eq, ← MonoidHom.comap_bot]
  rw [h_level, Modulus.stdLevelIndex_levelOfSubgroup, Subgroup.index_bot, card_eq_nat_card]

end New.LevelPlaces

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.PathData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = New.Data.piM`, of norm `M`, generates the product of the chosen
places, and Q is the product of the places of `ϑ`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Main definitions and results

* `New.Data.gridModulus`: the modulus `𝔪 = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`New.Data.gridModulus_one_ideal`).
* `New.Data.liftMove`, `New.Data.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `New.Data.IsPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `New.Data.gridPeriod`, `New.Data.IsProportional`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `New.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.
-/

noncomputable section

namespace New.Data

/-!
## The moduli and levels of the grids

* `New.Data.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus (`New.Data.gridModulus_ideal_le_triangleModulus_ideal`).
-/

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

section GridDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b : ℕ} (c : Bool)
  (l : ℕ) (n : Type) [Fintype n]

/-! ### Spaces, types, characters and levels -/

/-! ### Edges and identifications of spaces -/

/-- The step from the node `(i, j)` to `(i + 1, j)` of grid `z`, for `i + 1, j ≤ m` and a family
`ϑ x` of `m`-fold twists, is an edge family (`IsEdgeFamily`). The real Schwartz datum is the Fock
vector of `gridHarmonic`, a harmonic polynomial that is a highest weight vector for the lowest
`K`-types of both parameters. -/
lemma isEdgeFamily_grid_succ_left {z : Bool} {i j : ℕ} {I : Type} (ϑ : I → D.MFoldTwist)
    (hi : i + 1 ≤ D.m) (hj : j ≤ D.m) :
    IsEdgeFamily (fun x : I ↦ gridChar (ϑ x) z i) (D.gridKernel z i j)
      (D.gridKernel z (i + 1) j) true (D.gridHarmonic 0 true z i z i j (i + 1) j) :=
  isEdgeFamily_of_paramsCorrespond (fun x : I ↦ gridChar (ϑ x) z i) true
    (fun x : I ↦ gridChar_hasWeight (ϑ x) z i (D.GridIndex z i j))
    (fun x : I ↦ gridChar_hasWeight (ϑ x) z i (D.GridIndex z (i + 1) j))
    (D.paramsCorrespond_grid_succ_left z i j hi hj)

/-- The step from the node `(i, j)` to `(i, j + 1)` of grid `z`, for `i, j + 1 ≤ m` and a family
`ϑ x` of `m`-fold twists, is an edge family (`IsEdgeFamily`). -/
lemma isEdgeFamily_grid_succ_right {z : Bool} {i j : ℕ} {I : Type} (ϑ : I → D.MFoldTwist)
    (hi : i ≤ D.m) (hj : j + 1 ≤ D.m) :
    IsEdgeFamily (fun x : I ↦ gridChar (ϑ x) (!z) j) (D.gridKernel z i j)
      (D.gridKernel z i (j + 1)) false (D.gridHarmonic 0 false (!z) j z i j i (j + 1)) :=
  isEdgeFamily_of_paramsCorrespond (fun x : I ↦ gridChar (ϑ x) (!z) j) false
    (fun x : I ↦ gridChar_hasWeight (ϑ x) (!z) j (D.GridIndex z i j))
    (fun x : I ↦ gridChar_hasWeight (ϑ x) (!z) j (D.GridIndex z i (j + 1)))
    (D.paramsCorrespond_grid_succ_right z 0 i j hi hj (.inl rfl))

/-! ### Transposed lifts and lifts -/

lemma transposedChain_of_lt (hb : b < D.m) :
    transposedChain ϑ z b = pointTransposedLift ϑ z b ∘ₗ transposedChain ϑ z (b + 1) := by
  rw [transposedChain, ite_eq_left hb]

lemma transposedChain_self : transposedChain ϑ z D.m = LinearMap.id := by
  rw [transposedChain, ite_eq_right (lt_irrefl _), dite_eq_left rfl]

variable {ϑ}

/-- Let `k` lie in `stdLevel D.E n'`, the stabiliser of the standard lattice in the finite adelic
unitary group of index type `n'`. The pair `(1, k)` is the point of the adelic unitary group of
signs `s` with real part `1` and finite part `k`, and `G.det` is its determinant. The character
`gridChar ϑ c l n` of U(1)(𝔸) at this determinant is `∏_{w ∣ 𝔪} ψ_w(det k mod w)`. Here
`𝔪 = gridModulus ϑ` is the product of the chosen places to the power `D.natB` times the product of
the places of the twist `ϑ`. The family `ψ = gridTamePart ϑ c l` of characters of the residue
fields is `ω ^ (l + 1)`, times the tame part of `ϑ ^ (l + 1)` if `c` is true, where
`ω = D.chiMLocal` is a fixed family that is trivial outside the chosen places. The index type `n`
of the character is unrelated to `n'` and does not affect the value. -/
lemma gridChar_det {ϑ : D.MFoldTwist} (c : Bool) (l : ℕ) (n : Type) [Fintype n]
    {n' : Type} [Fintype n'] [DecidableEq n'] (s : n' → ℤˣ) (k : stdLevel D.E n') :
    (gridChar ϑ c l n).val (G.det (s := s) (1, k.val)) =
      (gridModulus ϑ).charOfTamePart (gridTamePart ϑ c l)
        ((gridModulus ϑ).reductionGL k).val.det := by
  refine (gridChar_hasWeight ϑ c l n).apply_det_eq_charOfTamePart (fun w hw ↦ ?_) _
  -- outside the modulus `w` is neither a chosen place nor in `ϑ.Q`, so the tame part is trivial
  obtain ⟨hw_chosen, hw_twist⟩ : ¬D.IsChosen w ∧ w ∉ ϑ.Q := by
    simpa [places_twistModulus] using hw
  have h_one : TameChar.one.tamePart w = (1 : MulChar (ResField w) ℂ) := rfl
  cases c <;> simp [liftTamePart, TameChar.pow, hw_chosen, h_one, ϑ.tamePart_eq_one w hw_twist]

/-- Let `𝔪 = 𝔟 Q` be the grid modulus of the twist `ϑ`, with `𝔟 = ϖ ^ D.natB` the grid modulus of
the trivial twist, and let `n` be the basis index set of the node `(z, a, b)`. The number
`levelIndex ϑ z a b` is the index in `GL_n(O_E / 𝔪)` of the level `nodeLevel` of the node. In the
grid `Ỹ` (`z = true`), and in the grid `Y` for `a ≠ 0`, this level is the kernel of reduction modulo
`𝔟`, and the index is the order of `GL_n(O_E / 𝔟)`. -/
lemma levelIndex_eq_card_GL_untwisted {ϑ : D.MFoldTwist} {z : Bool} {a b : ℕ}
    (h_node : z = true ∨ a ≠ 0) :
    levelIndex ϑ z a b = card (GL (D.GridIndex z a b) (D.gridModulus 1).ResidueRing) := by
  -- away from the `Y_b` the level is the kernel of reduction modulo `𝔟`, which is onto,
  -- so the index is the order of the target
  have h_onto :
      (GeneralLinearGroup.map (n := D.NodeIndex (z, a, b)) (reduceToTriangle ϑ true)).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun y ↦ by
      obtain ⟨k, rfl⟩ := Rows.reductionGL_surjective y
      exact ⟨(gridModulus ϑ).reductionGL k, Units.ext Modulus.factor_reductionGL⟩
  have h_level : nodeLevel ϑ (z, a, b) =
      (GeneralLinearGroup.map (n := D.NodeIndex (z, a, b)) (reduceToTriangle ϑ true)).ker := by
    rcases h_node with rfl | ha
    · simp [nodeLevel]
    · simp [nodeLevel, ha]
  rw [levelIndex, h_level, Subgroup.index_ker, h_onto, Subgroup.card_top, Nat.card_eq_fintype_card]

end GridDefs

end New.Data

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

namespace New

open _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

namespace IsSumOfRootsOfUnity

variable {N N' : ℕ} {z u : ℂ}

lemma zero : IsSumOfRootsOfUnity N 0 := ⟨0, by simp, by simp, rfl⟩

lemma of_isOfFinOrder (hu : IsOfFinOrder u) : IsSumOfRootsOfUnity 1 u :=
  ⟨{u}, by simp, by simpa using hu, by simp⟩

lemma mono (hz : IsSumOfRootsOfUnity N z) (hN : N ≤ N') : IsSumOfRootsOfUnity N' z :=
  hz.imp fun _ hs ↦ ⟨hs.1.trans hN, hs.2⟩

lemma mul_left (hz : IsSumOfRootsOfUnity N z) (hu : IsOfFinOrder u) :
    IsSumOfRootsOfUnity N (u * z) := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  refine ⟨s.map (u * ·), by simpa using h_card, ?_, by
    rw [Multiset.sum_map_mul_left, Multiset.map_id']⟩
  simpa using fun d hd ↦ hu.mul (h_root d hd)

/-- A sum over a finite type `X` of numbers that are sums of at most `N` roots of unity is a sum of
at most `card X * N` roots of unity. -/
lemma sum {X : Type*} [Fintype X] {f : X → ℂ} (hf : ∀ x : X, IsSumOfRootsOfUnity N (f x)) :
    IsSumOfRootsOfUnity (card X * N) (∑ x : X, f x) := by
  have h_exists : ∀ x : X,
      ∃ s : Multiset ℂ, s.card ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = f x := hf
  choose s h_card h_root h_sum using h_exists
  refine ⟨∑ x : X, s x, ?_, fun c hc ↦ ?_, by simp [Multiset.sum_sum, h_sum]⟩
  · simpa [Multiset.card_sum] using sum_le_card_nsmul univ _ N fun x _ ↦ h_card x
  · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 hc
    exact h_root x c hx

end IsSumOfRootsOfUnity

namespace Data

open _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist)

variable {ϑ}

variable {w : Finset (GridNode × GridNode)} {S : EdgeTuple ϑ}

/-- The factor `New.Data.edgeCharProd` of the edge characters is multiplicative in the family of
invertible matrices. -/
lemma edgeCharProd_mul (g g' : NodeFamily ϑ) (w : Finset (GridNode × GridNode)) :
    edgeCharProd (g * g') w = edgeCharProd g w * edgeCharProd g' w := by
  simp [edgeCharProd, prod_mul_distrib, field]

lemma isOfFinOrder_edgeCharProd (g : NodeFamily ϑ) (w : Finset (GridNode × GridNode)) :
    IsOfFinOrder (edgeCharProd g w) :=
  (CommMonoid.torsion ℂ).prod_mem fun e _ ↦
    show IsOfFinOrder (((edgeChar ϑ e).toUnitHom ((g e.2).det / (g e.1).det) : ℂˣ) : ℂ) from
      (edgeChar ϑ e).isOfFinOrder (Units.isUnit _).isOfFinOrder

/-- The action `New.Data.tupleAction` on tuples is a right action. -/
lemma tupleAction_mul (g g' : NodeFamily ϑ) (S : EdgeTuple ϑ) :
    tupleAction (g * g') S = tupleAction g' (tupleAction g S) := by
  funext e
  simp [tupleAction, Matrix.mul_assoc]

lemma tupleAction_one (S : EdgeTuple ϑ) : tupleAction 1 S = S := by
  funext e
  simp [tupleAction]

lemma mem_tuplesOn : S ∈ tuplesOn ϑ w ↔ ∀ e : GridNode × GridNode, e ∉ w → S e = 0 := by
  simp only [tuplesOn, mem_image, mem_univ, true_and]
  refine ⟨?_, fun hS ↦ ⟨fun e ↦ S e, funext fun e ↦ ?_⟩⟩
  · rintro ⟨x, rfl⟩ e he
    simp [updateFinset, he]
  · by_cases he : e ∈ w <;> simp [updateFinset, he, hS e]

lemma tuplesOn_empty : tuplesOn ϑ ∅ = {0} := by
  ext S
  simp [mem_tuplesOn, funext_iff]

/-- Let `edges` be a finite set of pairs of nodes and `e` a pair not in it; `tuplesOn ϑ edges` is
the set of tuples of matrices modulo `𝔪 = gridModulus ϑ` that vanish outside `edges`. A sum over
the tuples on `insert e edges` is a sum over the tuples on `edges` and over the matrix at `e`. -/
lemma sum_tuplesOn_insert {edges : Finset (GridNode × GridNode)} {e : GridNode × GridNode}
    {M : Type*} [AddCommMonoid M] (he : e ∉ edges) (F : EdgeTuple ϑ → M) :
    ∑ S ∈ tuplesOn ϑ (insert e edges), F S =
      ∑ S ∈ tuplesOn ϑ edges,
        ∑ y : Matrix (D.NodeIndex e.2) (D.NodeIndex e.1) (gridModulus ϑ).ResidueRing,
          F (update S e y) := by
  rw [← sum_product']
  -- split off the matrix at `e`; the inverse map puts it back
  refine sum_nbij' (fun S ↦ (update S e 0, S e)) (fun p ↦ update p.1 e p.2)
    (fun S hS ↦ ?_) (fun p hp ↦ ?_) (fun S _ ↦ by simp) (fun p hp ↦ ?_) fun S _ ↦ by simp
  · refine mem_product.2 ⟨mem_tuplesOn.2 fun e' he' ↦ ?_, mem_univ _⟩
    show update S e 0 e' = 0
    grind [mem_tuplesOn]
  · refine mem_tuplesOn.2 fun e' he' ↦ ?_
    show update p.1 e p.2 e' = 0
    grind [mem_tuplesOn]
  · have h_zero : p.1 e = 0 := mem_tuplesOn.1 (mem_product.1 hp).1 e he
    simp [← h_zero]

/-- A sum over the tuples supported on `w` does not change when each tuple is moved by a family of
invertible matrices at the nodes. -/
lemma sum_tuplesOn_tupleAction {M : Type*} [AddCommMonoid M] (g : NodeFamily ϑ)
    (F : EdgeTuple ϑ → M) :
    ∑ S ∈ tuplesOn ϑ w, F (tupleAction g S) = ∑ S ∈ tuplesOn ϑ w, F S := by
  have h_mem (g : NodeFamily ϑ) (S : EdgeTuple ϑ) (hS : S ∈ tuplesOn ϑ w) :
      tupleAction g S ∈ tuplesOn ϑ w :=
    mem_tuplesOn.2 fun e he ↦ by simp [tupleAction, mem_tuplesOn.1 hS e he]
  exact sum_nbij' (tupleAction g) (tupleAction g⁻¹) (h_mem g) (h_mem g⁻¹)
    (fun S _ ↦ by simp [← tupleAction_mul, tupleAction_one])
    (fun S _ ↦ by simp [← tupleAction_mul, tupleAction_one]) fun _ _ ↦ rfl

/-- For nodes `p` and `q` whose indices `p.2` and `q.2` are at most `(D.m, D.m)`, the number of
matrices from `NodeIndex q` to `NodeIndex p` (rows indexed by `p`, columns by `q`) over the residue
ring of `𝔪 = gridModulus ϑ` is at most `edgeMatrixCountBound ϑ`, the order of that residue ring to
the power `(2 * D.n D.m) ^ 2`. -/
lemma card_matrix_le_edgeMatrixCountBound {p q : GridNode} (hp : p.2 ≤ (D.m, D.m))
    (hq : q.2 ≤ (D.m, D.m)) :
    card (Matrix (D.NodeIndex p) (D.NodeIndex q) (gridModulus ϑ).ResidueRing) ≤
      edgeMatrixCountBound ϑ := by
  have hp_card : card (D.NodeIndex p) ≤ 2 * D.n D.m := D.card_gridIndex_le hp.1 hp.2
  have hq_card : card (D.NodeIndex q) ≤ 2 * D.n D.m := D.card_gridIndex_le hq.1 hq.2
  rw [card_congr Matrix.of.symm, card_fun, card_fun, ← pow_mul, edgeMatrixCountBound, sq]
  exact Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul hq_card hp_card)

end Data

open _root_.GRHReadable.New.Data _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {S S' : EdgeTuple ϑ}
  {z : Bool} {a₀ b₀ a b a' b' m : ℕ}

namespace GridPath

/-- The map on forms along a path depends only on the matrices at the edges of the path. -/
lemma formMap_congr (p : GridPath a₀ b₀ a b) (h_edges : ∀ e ∈ p.edges z, S e = S' e) :
    p.formMap S z = p.formMap S' z := by
  induction p with
  | nil => rfl
  | down p ih | right p ih =>
    simp only [edges, Finset.forall_mem_insert] at h_edges
    obtain ⟨h_last, h_old⟩ := h_edges
    rw [formMap, formMap, h_last, ih h_old]

/-- Both ends of an edge `(u, v)` of a path from `(a₀, b₀)` to `(a, b)` lie in the grid `z` of the
path and in the rectangle spanned by its ends: the pairs of indices satisfy
`(a₀, b) ≤ u.2 ≤ v.2 ≤ (a, b₀)` in the componentwise order. -/
lemma eq_and_le_of_mem_edges {p : GridPath a₀ b₀ a b} {u v : GridNode} (he : (u, v) ∈ p.edges z) :
    u.1 = z ∧
      v.1 = z ∧
      (a₀, b) ≤ u.2 ∧
      u.2 ≤ v.2 ∧
      v.2 ≤ (a, b₀) := by
  -- The edge is the last step, bounded by `GridPath.le_and_le`, or an edge of the shorter path.
  induction p with
  | nil => simp [edges] at he
  | @down a b p ih =>
    obtain ⟨ha, hb⟩ : a₀ ≤ a ∧ b + 1 ≤ b₀ := p.le_and_le
    rcases mem_insert.1 he with h_last | h_old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_last
      simp [ha, hb]
    · obtain ⟨hu, hv, h_lower, h_step, h_upper⟩ := ih h_old
      exact ⟨hu, hv, le_trans (by simp) h_lower, h_step, h_upper⟩
  | @right a b p ih =>
    obtain ⟨ha, hb⟩ : a₀ ≤ a ∧ b ≤ b₀ := p.le_and_le
    rcases mem_insert.1 he with h_last | h_old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_last
      simp [ha, hb]
    · obtain ⟨hu, hv, h_lower, h_step, h_upper⟩ := ih h_old
      exact ⟨hu, hv, h_lower, h_step, h_upper.trans (by simp)⟩

end GridPath

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.Moduli
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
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

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluedLattices
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gluing: residue rings, divided lattices, the congruence group and glued lattices

This file sets up the change of lattice at the chosen places for a divided splitting
`V : New.Rows.DividedSplitting N m a O z` of `V = V″ ⊕ V°`. It introduces the residue rings
modulo `ϖ²` and `ϖ²Q`, the conjugate kernel vector and the kernel summed over classes. It then
defines divided lattices, the congruence group of matrices that are `1` modulo `ϖ`, and product
forms. It constructs, for every matrix `s` modulo `ϖ²`, a lattice glued for `s`, and writes the
datum of the lift at `γ⁻¹ x` as a sum over the congruence group.

Here `O` is a descent pair with the space `W = O.W` of rank `r`. `N` indexes `V″`, `m` indexes
`V°`, `z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo
`ϖ²`, the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `New.inclMatrix` with `r` columns.
The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

## Main definitions and results

* `New.Rows.DividedLattice`, `New.Rows.DividedLattice.reducedInverse`: a point `γ` of G_f supported
  at the chosen places such that `ϖ γ⁻¹` is integral, and the reduction of `ϖ γ⁻¹` modulo `ϖ²`.
* `New.Rows.DividedSplitting.congruenceGroup`: the invertible `r × r` matrices modulo `ϖ²` that are
  `1` modulo `ϖ`.
* `New.Rows.DividedSplitting.productForm`: the form supported on the class of `(h, h°) γ` with the
  product of two vectors as its value. The product of vectors is `New.Rows.cartanProduct`.
* The datum. `New.Rows.DividedSplitting.exists_isGlued`: for every `s` there is a lattice glued for
  `s`. `New.Rows.DividedSplitting.IsGlued.indicator_eq_sum`: the datum of the lift at `γ⁻¹ x` is the
  sum of the translates of the product datum under the congruence group.

Notions from other files:
* `New.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `New.LevelPlaces.levelModulus`: `levelModulus c` is the modulus ϖ^c·Q, and `levelModulus c false`
  is ϖ^c.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.Rows.liftMod`: A chosen lift of an invertible matrix modulo an ideal to an integral point of
  G_f that is 1 outside the places dividing the ideal and their conjugates.
-/

noncomputable section

namespace New.Rows

/-!
## Residue rings modulo ϖ² and ϖ²Q and the divided splitting

* `New.Rows.DividedSplitting.genResidue_smul_eq_inclMatrix_iff`: a matrix agrees with an inclusion
  matrix modulo `ϖ²` after multiplication by `ϖ` exactly when they agree at every chosen place.
-/

section DividedSplitting

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Modulus _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Gf _root_.Sum _root_.Set.Sum _root_.GRHReadable.New.LevelPlaces _root_.Quotient _root_.Ideal.Quotient _root_.Set.Quotient

section

variable {E r n N m a : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [Fintype m] {S : LevelPlaces E}

/-- The block diagonal matrix of two integral unitary matrices, reindexed by `ε`, is integral. Its
reduction along a homomorphism `f` from the integral finite adeles is the block diagonal matrix of
the two reductions. -/
lemma map_block_eq_blockGL [DecidableEq m] [DecidableEq N] {R : Type*} [CommRing R] (f : Ô E →+* R)
    (ε : N ⊕ m ≃ n) (k : stdLevel E N) (l : stdLevel E m) :
    ∃ h, stdLevel.map (S := R) n f ⟨U.block ε (k, l), h⟩ =
      reindexGL ε (blockGL (stdLevel.map N f k, stdLevel.map m f l)) := by
  -- Compare entries, indexed through `ε` by the indices of the two blocks.
  refine ⟨?_, ?_⟩
  · simp [mem_stdLevel, mem_stdLevel.1, reindex_equiv ε]
  · simp [Units.ext_iff, ← ext_iff, reindex_equiv ε, ← ZeroMemClass.zero_def]

end

/-! ### The splitting and the generator `ϖ` -/

end DividedSplitting

/-!
## The conjugate kernel vector and the kernel summed over classes

The theta kernels (`New.modKernelStdSpace`) of the space `O.W` of a descent pair `O`
(`New.DescentPair`) with the standard definite space `I_m` on the indices `m` are packaged in two
ways.

* `New.Rows.kernelVector`: the vector of conjugate kernels for a basis of polynomials in the columns
  of sign `-1`. It is used for `V°`.
* `New.Rows.kernelClassSum`: the kernel with the polynomial of a vector `y h` in the columns of sign
  `1`, summed over the classes `h` of level `New.Rows.rowFixingLevel`. It is used for `V″`.

`New.fockLetters` and `New.letterPoly` substitute for each variable the sum of the variables at the
basis vectors of `O.W` of a given sign and number.
-/

/-! ## Divided lattice points, the congruence group and product forms -/

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.GridFirstColumns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.floorGroup_zero _root_.GRHReadable.New.Floors.FloorGroups.floorWeyl_mem_floorGroup _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.FloorGroups.partialUnitriangularGroup_add_two_eq_besselU _root_.GRHReadable.New.Floors.FloorGroups.splitGram_col _root_.GRHReadable.New.Floors.FloorGroups.splitGram_eq_ite_oppositeIndex _root_.GRHReadable.New.Floors.FloorGroups.splitGram_mulVec_and_vecMul_apply _root_.GRHReadable.New.Floors.FloorGroups.weylElem_star _root_.GRHReadable.New.Floors.FloorGroups.weylElem_update _root_.GRHReadable.New.Floors.FloorGroups.weylElem_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_besselU _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_floorGroup _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Periods on the diagonal and path data on the first path

The first path goes from `Ỹ^m_0` to `Ỹ^0_0 = Y₀ ⊕ E ẽ₀` and from `Y₀` to `Y_m`. Its spaces are the
nodes `(z, 0, i)`, the first columns of the two grids: `(false, 0, i)` is `Y_i` and `(true, 0, i)`
is `Ỹ^i_0`. A form on `Ỹ^m_0` and a conjugate form on `Y_m` move down these columns by transposed
lifts and meet at `i = 0`. The product `Ψ¹` of the point data of the edges computes the period of
the two iterated transposed lifts `New.Data.transposedChain`. The sum `Ψ⁰` of the translates of
`Ψ¹`, weighted by the characters of the edges, is a path datum, and its period is the number of
translates times that of `Ψ¹`.

## Main definitions and results

* `New.Data.exists_petersson_eq_diagonalPeriodForm`: the period with a form on `Ỹ^0_0`, as a
  functional of the form on `Y₀`, is a Petersson product.
* `New.Data.diagonalPeriodForm_tupleAction`: translating the matrices by a family that is `1` at
  the ends and `diag(g, 1)` at `(0, 0)` of the `Ỹ`, `g` being its member at `(0, 0)` of the `Y`,
  multiplies the period by the characters of the edges.
* `New.Data.firstPointDatum`, `New.Data.firstPathDatum`: the functions `Ψ¹` and `Ψ⁰`.
* `New.Data.exists_isPathDatum_diagonalPeriodForm_eq`: the period of the iterated transposed lifts
  is a constant times the period of path data on the first path.

Notions from other files:
* `New.Data.triangleModulus`: the modulus `𝔪₀ = π_M Q` for the chain of the `Y` and `𝔟 = π_M ^ b`
  for that of the `Ỹ`, with `π_M = D.piM`. `New.Data.gridModulus` is `𝔪 = 𝔟Q`, where `Q` comes
  from the twist `ϑ`. `New.Data.triangleGLCard` is the index `n_𝔪₀(Y_i)` or `n_𝔟(Ỹ^i_0)`.
* `New.Data.levelIndex`: the index of the level `New.Data.nodeLevel` at a node, which is the level
  `𝔪` at the `Y_i` and the level `𝔟` elsewhere.
* `New.Data.diagonalPeriodForm`: the period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j`
  along the embedding of unitary groups, shifted on the line by a scalar from the twist, at a real
  point.
* `New.Data.EdgeTuple`: a matrix modulo `𝔪` for each pair of nodes. A `NodeFamily` of invertible
  matrices acts on it by `New.Data.tupleAction`; `New.Data.edgeCharProd` is the product of the
  characters of the edges at the determinants of such a family.
* `New.GridPath.formMap`: the composite of the maps by the matrices of a tuple along a path.
-/

noncomputable section

namespace New.Data

/-!
## Periods on the diagonal and translates along the first column

The period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j` does not see a common translation.
-/
section GridStart

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Space _root_.GRHReadable.New.Gf _root_.GRHReadable.New.LevelPlaces

variable {P : Parameters}

/-- The mean of the indicator of the invertible matrices over a finite ring is the share of
invertible matrices. -/
lemma finMean_isUnit_indicator {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype R]
    [DecidablePred fun x : Matrix n n R ↦ IsUnit x] [Fintype (GL n R)] :
    finMean (fun x : Matrix n n R ↦ if IsUnit x then (1 : ℂ) else 0) =
      card (GL n R) / card R ^ card n ^ 2 := by
  simp [finMean, card_congr of.symm, sq, pow_mul, ↓finsum_eq_sum_of_fintype,
    (card_congr (.ofInjective _ Units.val_injective)).trans (card_subtype IsUnit)]

/-- The edges of a first column in the two grids are disjoint. -/
lemma disjoint_edges_column {D : Data P} {b : ℕ} (hb : b ≤ D.m) :
    Disjoint ((GridPath.column hb).edges false) ((GridPath.column hb).edges true) := by
  rw [disjoint_left]
  rintro ⟨u, v⟩ h_false h_true
  have hu_false : u.1 = false := (GridPath.eq_and_le_of_mem_edges h_false).1
  have hu_true : u.1 = true := (GridPath.eq_and_le_of_mem_edges h_true).1
  simp [hu_false] at hu_true

/-- Let `π_M = D.piM`, let `Q` be the product of the places of a twist `ϑ`, and put `𝔪₀ = π_M Q` and
`𝔪 = π_M ^ D.natB * Q` (`gridModulus ϑ`). For the space `Y_j` at the node `(false, 0, j)`, the order
`triangleGLCard false ϑ j` of `GL(Y_j)` modulo `𝔪₀` is a number `C`, the same for all `ϑ`, times
`levelIndex ϑ false 0 j`. -/
lemma exists_triangleGLCard_eq_mul_levelIndex (D : Data P) (j : ℕ) :
    ∃ C : ℂ, ∀ ϑ : D.MFoldTwist, D.triangleGLCard false ϑ j = C * levelIndex ϑ false 0 j := by
  -- Both sides count invertible matrices, the left one modulo `𝔪₀` and the right one modulo `𝔪`.
  refine ⟨(card (D.triangleModulus false 1).ResidueRing / card (D.gridModulus 1).ResidueRing) ^
    card (D.Y j) ^ 2, fun ϑ ↦ ?_⟩
  let R₀ : Type := (D.triangleModulus false ϑ).ResidueRing
  let R : Type := (gridModulus ϑ).ResidueRing
  -- The level at `Y_j` is trivial by definition.
  have h_index : levelIndex ϑ false 0 j = card (GL (D.Y j) R) :=
    congrArg Nat.cast (Subgroup.index_bot.trans Nat.card_eq_fintype_card)
  -- The reduction from `𝔪` to `𝔪₀` is onto and local, so it keeps the share of invertible
  -- matrices, which is the mean of their indicator.
  have h_share : (D.triangleGLCard false ϑ j : ℂ) / card R₀ ^ card (D.Y j) ^ 2 =
      card (GL (D.Y j) R) / card R ^ card (D.Y j) ^ 2 := by
    let π := (reduceToTriangle ϑ false).mapMatrix (m := D.Y j)
    have h_surj : Surjective (reduceToTriangle ϑ false) := factor_surjective _
    have h_unit (x : Matrix (D.Y j) (D.Y j) R) : IsUnit (π x) ↔ IsUnit x := by
      simp [π, isUnit_iff_isUnit_det, ← RingHom.map_det, -RingHom.mapMatrix_apply]
    calc _ = finMean fun x ↦ if IsUnit (π x) then (1 : ℂ) else 0 :=
        finMean_isUnit_indicator.symm.trans (finMean_comp_surjective π.toAddMonoidHom
          h_surj.comp_left.comp_left fun x ↦ if IsUnit x then 1 else 0).symm
      _ = _ := by simpa only [h_unit] using finMean_isUnit_indicator
  -- In the ratio of the norms of `𝔪₀` and `𝔪` the factor from the primes of `ϑ` cancels.
  have h_ratio : (card (D.triangleModulus false 1).ResidueRing / card
    (D.gridModulus 1).ResidueRing : ℂ) =
      card R₀ / card R := by simp [R₀, R, card_residueRing_twistModulus, mul_div_mul_right,
        prod_eq_zero_iff]
  rw [h_index, h_ratio, div_pow, div_mul_comm, ← h_share, div_mul_cancel₀ _ (by simp)]

/-- The period of a conjugate form `y` on `Y^j_j` (grid `false`) and a form `φ` on `Ỹ^j_j` (grid
`true`) at the real point `g` does not change when `y` is translated by a finite adelic point `u` of
the unitary group and `φ` by the block matrix `diag(u, 1)`. -/
lemma diagonalPeriodForm_formRep (D : Data P) (ϑ : D.MFoldTwist) {j : ℕ} {hj : j ≤ D.m}
    {g : GInf D.E (D.gridSigns true 0 j j)} (u : Gf D.E (D.GridIndex false j j))
    (y : D.GridForm false j j) (φ : D.GridForm true j j) :
    diagonalPeriodForm ϑ hj g
        ((D.gridSpace 0 false j j).formRep (D.gridKernel false j j true) u y)
        ((D.gridSpace 0 true j j).formRep (D.gridKernel true j j true)
          (U.block (D.gridDiagEquiv j) (u, 1)) φ) =
      diagonalPeriodForm ϑ hj g y φ := by
  -- Both periods are integrals of `F`, the left one translated by `u`; `F` is invariant under the
  -- rational points, so its integral does not change.
  let ι (x : New.G D.E (D.gridSigns false 0 j j)) : New.G D.E (D.gridSigns true 0 j j) :=
    .reindex (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj)
      (.sum (x, 1, (gridModulus ϑ).flipScalar ^ j))
  let F (x : New.G D.E (D.gridSigns false 0 j j)) : ℂ := y.1 x * φ.1 (ι x * (g, 1))
  have h_rat : (gridSpace 0 false j j).Γ.FixesLeft F := fun γ hγ x ↦ by
    let γ' : New.G D.E (D.gridSigns true 0 j j) :=
      .reindex (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj) (.sum (γ, 1))
    -- Membership in `Γ` is rationality; the block sum with `1` keeps it.
    have hγ' : γ' ∈ (gridSpace 0 true j j).Γ := by
      simp_all [γ', gridSpace_diag hj, mem_Gamma_iff_range, Space.reindex, Space.sum, ← map_inv,
        reindex_equiv (D.gridDiagEquiv j), -coe_units_inv, -RingHom.mem_range, fromBlocks_multiply]
    have h_mul : ι (γ * x) = γ' * ι x := by simp [ι, γ', ← map_mul]
    simp only [F, h_mul, mul_assoc, y.2.rat_mul _ hγ, φ.2.rat_mul _ hγ']
  have h_cont : Continuous F := y.2.continuous.mul (φ.2.continuous.comp (by fun_prop))
  have h_int (y : D.GridForm false j j) (φ : D.GridForm true j j) : diagonalPeriodForm ϑ hj g y φ =
      ∫ x, y.1 x * φ.1 (ι x * (g, 1)) ∂(D.gridSpace 0 false j j).quotMeasure := by
    simp [periodPairing, ι]
  have h_mul (x) : ι (x * (1, u)) = ι x * (1, U.block (D.gridDiagEquiv j) (u, 1)) := by
    refine Prod.ext ?_ ?_
    · simp [ι, Prod.mul_def]
      rfl
    · refine .trans ?_ ((U.block _).map_mul (x.2, (gridModulus ϑ).flipScalar Unit ^ j) (u, 1))
      simp
      rfl
  rw [h_int, h_int, ← (integral_comp_mul_right u h_rat h_cont).1]
  simp only [F, h_mul] -- before `Prod.mul_def` takes the product in `h_mul` apart
  simp [Prod.mul_def]

/-- Put `m = D.m` and `𝔪 = gridModulus ϑ`. Let `S` be a tuple of matrices modulo `𝔪`, one for each
pair of nodes, and `F` a form at the end `(z, 0, m)` of the first column. Let the family `g` of
invertible matrices modulo `𝔪` be `1` at that end, and let `k` be an integral lift of `g (z, 0, b)`,
equal to `1` if `b = m`. Translate `S` by `g`, map `F` down the column to `(z, 0, b)` by `formMap`,
and translate the image on the right by `k`. The result is the image of `F` for `S` times
`edgeCharProd g`, the product over the edges from `p` to `q` of the column of their characters at
`det (g q) / det (g p)`. -/
lemma formRep_formMap_column_tupleAction {D : Data P} {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    {z : Bool} {b : ℕ} (hb : b ≤ D.m)
    (hg_end : g (z, 0, D.m) = 1) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m)
    (k : stdLevel D.E (D.NodeIndex (z, 0, b))) (hk : g (z, 0, b) = (gridModulus ϑ).reductionGL k)
    (hk_end : b = D.m → k = 1) :
    (D.gridSpace 0 z 0 b).formRep (D.gridKernel z 0 b true) k.val
        ((GridPath.column hb).formMap (tupleAction g S) z F) =
      edgeCharProd g ((GridPath.column hb).edges z) • (GridPath.column hb).formMap S z F := by
  -- Downward induction on `b`: across the edge from `(0, b)` to `(0, b + 1)` the translation by
  -- `k` becomes one by a lift `u` of `g (z, 0, b + 1)`, at the price of the character of the edge.
  induction hb using Nat.decreasingInduction with
  | self => simp [GridPath.column_self, GridPath.formMap, GridPath.edges, edgeCharProd, hk_end rfl]
  | of_succ b hb ih =>
    let u : stdLevel D.E (D.NodeIndex (z, 0, b + 1)) :=
      if b + 1 = D.m then 1 else Rows.liftMod (g (z, 0, b + 1))
    have hu : g (z, 0, b + 1) = (gridModulus ϑ).reductionGL u := by grind [reductionGL_liftMod]
    have h_edge (x : D.GridForm z 0 (b + 1)) :
        (D.gridSpace 0 z 0 b).formRep (D.gridKernel z 0 b true) k.1
            (transposedMove (tupleAction g S (columnEdge z 0 b)) x) =
          edgeCharProd g {columnEdge z 0 b} • transposedMove (S (columnEdge z 0 b))
            ((D.gridSpace 0 z 0 (b + 1)).formRep (D.gridKernel z 0 (b + 1) true) u.1 x) := by
      simp only [tupleAction, hk, hu]
      -- The Weil representation moves the translations from the matrix to the two forms.
      refine ((D.isEdgeFamily_grid_succ_right (z := z) id zero_le hb).isArrow_modDatum.2
        |>.formRep_formLift_of_eq_smul (pairWeil_modDatum_single k u) _).trans ?_
      simp [gridChar_det, edgeCharProd, edgeChar, hk, hu, div_eq_mul_inv]
      rfl -- Both sides are the transposed lift that defines `transposedMove`.
    have he : columnEdge z 0 b ∉ (GridPath.column hb).edges z := by
      intro h_mem
      obtain ⟨-, -, h_le, -⟩ := GridPath.eq_and_le_of_mem_edges h_mem
      simp at h_le
    simp only [GridPath.column_of_lt hb, GridPath.formMap, GridPath.edges, LinearMap.comp_apply]
    rw [h_edge, ih u hu (ite_eq_left ·), map_smul, smul_smul]
    simp [edgeCharProd, prod_insert he]

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ`, one at each node, that is `1`
at the ends `(z, 0, D.m)` of both first columns and is the block matrix `diag(g (false, 0, 0), 1)`
at `(true, 0, 0)`. Map a conjugate form `y'` on `Y_m` and a form `φ` on `Ỹ^m_0` down these columns
by the matrices `S`, and take the period at the real point `gInf`. Replacing the matrix from `p` to
`q` by `(g q)⁻¹ * S (p, q) * g p` multiplies this period by `edgeCharProd`, the product over the
edges of both columns of their characters at `det (g q) / det (g p)`. -/
lemma diagonalPeriodForm_tupleAction {D : Data P} {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    (hg_end : ∀ z : Bool, g (z, 0, D.m) = 1)
    (hg_diag : g (true, 0, 0) = blockInlGL (D.gridDiagEquiv 0) (g (false, 0, 0)))
    (gInf : GInf D.E (D.gridSigns true 0 0 0)) (y' : D.GridForm false 0 D.m)
    (φ : D.GridForm true 0 D.m) (S : EdgeTuple ϑ) :
    diagonalPeriodForm ϑ zero_le gInf
        ((GridPath.column D.m.zero_le).formMap (tupleAction g S) false y')
        ((GridPath.column D.m.zero_le).formMap (tupleAction g S) true φ) =
      edgeCharProd g (TwoGridPath.first D.m).edges * diagonalPeriodForm ϑ zero_le gInf
        ((GridPath.column D.m.zero_le).formMap S false y')
        ((GridPath.column D.m.zero_le).formMap S true φ) := by
  -- A lift `u` of `g (false, 0, 0)` translates both forms, and the period does not see it.
  let u : stdLevel D.E (D.NodeIndex (false, 0, 0)) := Rows.liftMod (g (false, 0, 0))
  have hu : (gridModulus ϑ).reductionGL u = g (false, 0, 0) := reductionGL_liftMod _
  obtain ⟨h_block, h_red⟩ := map_block_eq_blockGL (gridModulus ϑ).reduction (D.gridDiagEquiv 0) u 1
  let u' : stdLevel D.E (D.NodeIndex (true, 0, 0)) :=
    ⟨U.block (D.gridDiagEquiv 0) (u.1, 1), h_block⟩
  have hu' : g (true, 0, 0) = (gridModulus ϑ).reductionGL u' := by
    refine hg_diag.trans (.trans ?_ h_red.symm)
    simp [← hu, Modulus.reductionGL]
  have hm : 0 ≠ D.m := by simp [m_eq_two_mul_varrho_add_two]
  let p : GridPath 0 D.m 0 0 := .column D.m.zero_le
  have h_char : edgeCharProd g (TwoGridPath.first D.m).edges =
      edgeCharProd g (p.edges false) * edgeCharProd g (p.edges true) :=
    prod_union (disjoint_edges_column _)
  have h_false : (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 true) u.1
        (p.formMap (tupleAction g S) false y') =
      edgeCharProd g (p.edges false) • p.formMap S false y' :=
    formRep_formMap_column_tupleAction _ (hg_end false) S y' u hu.symm (absurd · hm)
  have h_true : (D.gridSpace 0 true 0 0).formRep (D.gridKernel true 0 0 true) u'.1
        (p.formMap (tupleAction g S) true φ) =
      edgeCharProd g (p.edges true) • p.formMap S true φ :=
    formRep_formMap_column_tupleAction _ (hg_end true) S φ u' hu' (absurd · hm)
  -- `erw`: the index set of the node `(z, 0, 0)` is `D.GridIndex z 0 0` only by definition.
  erw [← diagonalPeriodForm_formRep D ϑ u.1, h_false, h_true]
  rw [h_char, LinearMap.map_smul₂, map_smul, smul_smul, smul_eq_mul]

end GridStart

/-!
## Path data on the first path

The product `Ψ¹` of the point data of the edges is symmetrized to the path datum `Ψ⁰`, the sum of
its translates.
-/

section GridFirstColumns

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MulAction _root_.Equiv

variable {P : Parameters} {D : Data P}

/-- For a set `w` of pairs of nodes, `tuplesOn ϑ w` is the set of tuples of matrices modulo
`gridModulus ϑ`, one for each pair of nodes, that are zero outside `w`. A tuple on the union of
disjoint sets `w` and `w'` is glued by `Finset.piecewise` from a tuple on `w` and one on `w'`, so a
sum over tuples on the union is a double sum. -/
lemma sum_tuplesOn_union {ϑ : D.MFoldTwist} {w w' : Finset (GridNode × GridNode)}
    (hw : Disjoint w w') (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (w ∪ w'), F S =
      ∑ S ∈ tuplesOn ϑ w, ∑ S' ∈ tuplesOn ϑ w', F (w.piecewise S S') := by
  rw [← sum_product']
  -- The inverse of gluing cuts a tuple into its parts on `w` and off `w`.
  refine sum_nbij' (fun S ↦ (w.piecewise S 0, w.piecewise 0 S)) (fun p ↦ w.piecewise p.1 p.2)
    (fun S hS ↦ by simp_all +contextual [mem_tuplesOn, Finset.piecewise])
    (fun p hp ↦ by simp_all +contextual [mem_tuplesOn, Finset.piecewise])
    (fun S _ ↦ by simp [piecewise_same]) (fun p hp ↦ ?_) fun S _ ↦ by simp [piecewise_same]
  simp only [mem_product, mem_tuplesOn] at hp
  ext e : 2 <;> by_cases he : e ∈ w <;> simp [he, hp, disjoint_left.1 hw]

/-- The edges of the column from `(0, m)` down to `(0, b)` in the grid `z` are those from `(0, i)`
to `(0, i + 1)` with `b ≤ i < m`. -/
lemma edges_column {z : Bool} {b : ℕ} (hb : b ≤ D.m) :
    (GridPath.column hb).edges z = (Ico b D.m).image (columnEdge z 0) := by
  induction hb using Nat.decreasingInduction with
  | self => simp [GridPath.column_self, GridPath.edges]
  | of_succ b hb ih =>
    simp [GridPath.column_of_lt hb, GridPath.edges, ih, ← insert_Ico_add_one_left_eq_Ico hb]

/-- An edge lies on the first path exactly when it is an edge of the first column of a grid. -/
lemma mem_edges_first {e : GridNode × GridNode} :
    e ∈ (TwoGridPath.first D.m).edges ↔ ∃ z : Bool, ∃ i < D.m, columnEdge z 0 i = e := by
  simp [TwoGridPath.edges, TwoGridPath.first, edges_column]

/-! ### The point data -/

/-- The product of the point data from `(0, b)` to `(0, m)` depends only on the matrices of the
edges between these two nodes. -/
lemma columnPointDatum_congr {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} {S S' : EdgeTuple ϑ}
    (hS : ∀ i ∈ Ico b D.m, S (columnEdge z 0 i) = S' (columnEdge z 0 i)) :
    columnPointDatum z b S = columnPointDatum z b S' :=
  prod_congr rfl fun i hi ↦ by rw [hS i hi]

/-- A value of `Ψ¹` is `0` or `1`, so it is a sum of at most one root of unity. -/
lemma isSumOfRootsOfUnity_firstPointDatum {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) :
    IsSumOfRootsOfUnity 1 (firstPointDatum S) := by
  by_cases hS : firstPointDatum S = 0
  · simpa only [hS] using IsSumOfRootsOfUnity.zero
  have h_one (z : Bool) (hz : columnPointDatum z 0 S ≠ 0) : columnPointDatum z 0 S = 1 :=
    prod_eq_one fun i hi ↦ by grind [edgePointDatum, prod_ne_zero_iff.1 hz i hi]
  rw [firstPointDatum, h_one _ (left_ne_zero_of_mul hS), h_one _ (right_ne_zero_of_mul hS), mul_one]
  exact .of_isOfFinOrder .one

/-- Let `y` be a matrix modulo `𝔪 = gridModulus ϑ` from the space `Y_b` at the node `(false, 0, b)`
to `Y_(b+1)`. If `edgePointDatum false b y` is nonzero, that is, `y` reduces to the standard
inclusion modulo `𝔪₀ = triangleModulus false ϑ`, then `y` has a left inverse modulo `𝔪`, because
`𝔪₀` and `𝔪` have the same primes. -/
lemma hasLeftInv_of_edgePointDatum_ne_zero {ϑ : D.MFoldTwist} {b : ℕ}
    {y : Matrix (D.NodeIndex (false, 0, b + 1)) (D.NodeIndex (false, 0, b))
      (gridModulus ϑ).ResidueRing} (hy : edgePointDatum false b y ≠ 0) : HasLeftInv y := by
  -- The transposed inclusion times `y` reduces to `1`, so it is invertible. (`erw`: the index
  -- set at `(0, b + 1)` is the sum of that at `(0, b)` and a finite set only by definition.)
  let J : Matrix (D.NodeIndex (false, 0, b + 1)) (D.NodeIndex (false, 0, b))
      (gridModulus ϑ).ResidueRing := inclMatrix _ .inl
  have h_red : y.map (reduceToTriangle ϑ false) = inclMatrix _ .inl := Pi.support_single_subset hy
  have h_unit : IsUnit (Jᵀ * y) := isUnit_of_mapMatrix (reduceToTriangle ϑ false) <| by
    simp only [J, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map]
    erw [h_red, map_inclMatrix, inclMatrix_transpose_mul_self .inl]
    exact isUnit_one
  exact ⟨_ * Jᵀ, (Matrix.mul_assoc ..).trans h_unit.val_inv_mul⟩

/-! ### The period -/

/-- Both `pointTransposedLift` and `transposedMove y` are transposed theta lifts from forms at
`(0, b + 1)` to forms at `(0, b)` of the grid `z`. The datum of the first is the indicator of the
inclusion matrix modulo `triangleModulus z ϑ`, scaled by the order `triangleGLCard z ϑ b`; that of
the second is the indicator of the single matrix `y` modulo `𝔪`. The first is `triangleGLCard z ϑ b`
times the sum of the second over `y`, weighted by the point datum `edgePointDatum` of the edge. -/
lemma pointTransposedLift_eq_sum {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} :
    pointTransposedLift ϑ z b = (triangleGLCard z ϑ b : ℂ) •
      ∑ y : Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing,
        edgePointDatum z b y • transposedMove (ϑ := ϑ) y := by
  -- Pull the datum back along the reduction from `𝔪`, then expand it in indicator functions;
  -- `rfl` identifies the pullback with `edgePointDatum` and each summand with `transposedMove`.
  erw [pointTransposedLift, modTransposedLift, ← modDatum_factor, modDatum_eq_sum]
  simp only [map_sum, map_smul]
  rfl

/-- Let `b ≤ m = D.m` and take the first column of the grid `z` from `(0, m)` down to `(0, b)`. With
`π_M = D.piM`, `𝔟 = π_M ^ D.natB` and `Q` the product of the places of `ϑ`, the modulus
`triangleModulus z ϑ` is `π_M Q` for `false` and `𝔟` for `true`, and `triangleGLCard z ϑ i` is the
order of `GL` of the node `(0, i)` modulo it. The composite `transposedChain ϑ z b` of the
transposed theta lifts `pointTransposedLift` along the column is the product of these orders,
`b ≤ i < m`, times a sum over the tuples `S` of matrices modulo `𝔪 = 𝔟Q` on its edges: the composite
`formMap` of the transposed lifts whose data are the single matrices of `S`, weighted by the
indicator `columnPointDatum z b S` that each matrix reduces to the standard inclusion modulo
`triangleModulus z ϑ`. -/
lemma transposedChain_eq_sum {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} (hb : b ≤ D.m) :
    transposedChain ϑ z b = (∏ i ∈ Ico b D.m, (triangleGLCard z ϑ i : ℂ)) •
      ∑ S ∈ tuplesOn ϑ ((GridPath.column hb).edges z),
        columnPointDatum z b S • (GridPath.column hb).formMap S z := by
  induction hb using Nat.decreasingInduction with
  | self => simp [transposedChain_self, GridPath.column_self, GridPath.edges, GridPath.formMap,
      tuplesOn_empty, columnPointDatum]
  | of_succ b hb ih =>
    -- The factors and the maps of the later edges do not see the matrix `y` of the new edge.
    let M := Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing
    have h_new : columnEdge z 0 b ∉ (GridPath.column hb).edges z := by simp [edges_column]
    have h_datum (S : EdgeTuple ϑ) (y : M) :
        columnPointDatum z b (update S (columnEdge z 0 b) y) =
          edgePointDatum z b y * columnPointDatum z (b + 1) S := by
      rw [columnPointDatum, prod_eq_prod_Ico_succ_bot hb, update_self]
      exact congrArg _ (columnPointDatum_congr (by grind))
    have h_map (S : EdgeTuple ϑ) (y : M) :
        (GridPath.column hb).formMap (update S (columnEdge z 0 b) y) z =
          (GridPath.column hb).formMap S z := GridPath.formMap_congr _ (by grind)
    rw [transposedChain_of_lt ϑ hb, ih, pointTransposedLift_eq_sum, GridPath.column_of_lt hb,
      GridPath.edges,
      sum_tuplesOn_insert h_new, sum_comm, prod_eq_prod_Ico_succ_bot hb]
    ext φ : 1
    simp [GridPath.formMap, h_datum, h_map, smul_sum, smul_smul, mul_assoc, mul_left_comm]

/-- In the grid of the `Ỹ` the iterated transposed lifts `transposedChain` along the first column do
not depend on the twist. -/
lemma transposedChain_one_true_eq_transposedChain {b : ℕ} (ϑ : D.MFoldTwist) (hb : b ≤ D.m) :
    D.transposedChain 1 true b = transposedChain ϑ true b := by
  induction hb using Nat.decreasingInduction with
  | self => rw [transposedChain_self, transposedChain_self]
  | of_succ b hb ih => rw [transposedChain_of_lt 1 hb, transposedChain_of_lt ϑ hb, ih,
      show D.pointTransposedLift 1 true b = pointTransposedLift ϑ true b from rfl]

/-- Let `ϑ` be an m-fold twist (`MFoldTwist`), `y'` a conjugate form on `Y_m` and `φ` a form on
`Ỹ^m_0`. Move them to `Y₀` and `Ỹ^0_0` by `transposedChain`, the composites of transposed theta
lifts down the first columns of the two grids `Y` (`false`) and `Ỹ` (`true`). The pairing of the
images by a bilinear form `B` equals a product times a sum. The product runs over `i < D.m` and both
grids `z` of `triangleGLCard z ϑ i`, the order of `GL` at the node `(z, 0, i)` modulo
`triangleModulus z ϑ`. The sum runs over the tuples `S ∈ tuplesOn ϑ` of matrices on the edges of the
first path `TwoGridPath.first D.m`, which goes down both first columns. Its term is
`firstPointDatum S`, the indicator that each matrix reduces to the standard inclusion modulo
`triangleModulus z ϑ`, times `B` of the two forms mapped down the columns by `S` (`formMap`). -/
lemma pairing_transposedChain_eq_sum {ϑ : D.MFoldTwist}
    (B : D.GridForm false 0 0 →ₗ[ℂ] D.GridForm true 0 0 →ₗ[ℂ] ℂ)
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    B (transposedChain ϑ false 0 y') (D.transposedChain 1 true 0 φ) =
      (∏ i ∈ range D.m, (triangleGLCard false ϑ i : ℂ) * triangleGLCard true ϑ i) *
        ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges, firstPointDatum S *
          B ((GridPath.column D.m.zero_le).formMap S false y')
            ((GridPath.column D.m.zero_le).formMap S true φ) := by
  set p : GridPath 0 D.m 0 0 := .column D.m.zero_le
  have h_disjoint : Disjoint (p.edges false) (p.edges true) := disjoint_edges_column _
  have h_glue_true (S S' : EdgeTuple ϑ) :
      ∀ e ∈ p.edges true, (p.edges false).piecewise S S' e = S' e :=
    fun e he ↦ piecewise_eq_of_notMem _ _ _ (disjoint_right.1 h_disjoint he)
  have h_mem (z : Bool) : ∀ i ∈ Ico 0 D.m, columnEdge z 0 i ∈ p.edges z := by
    simp +contextual [p, edges_column]
  -- Of a tuple glued from `S` and `S'` the column of the `Y` sees `S`, that of the `Ỹ` sees `S'`.
  have h_datum (S S' : EdgeTuple ϑ) : firstPointDatum ((p.edges false).piecewise S S') =
      columnPointDatum false 0 S * columnPointDatum true 0 S' := by
    rw [firstPointDatum, columnPointDatum_congr fun i hi ↦ h_glue_true S S' _ (h_mem true i hi),
      columnPointDatum_congr fun i hi ↦ piecewise_eq_of_mem _ _ _ (h_mem false i hi)]
  have h_formMap_false (S S' : EdgeTuple ϑ) :
      p.formMap ((p.edges false).piecewise S S') false = p.formMap S false :=
    p.formMap_congr fun e ↦ piecewise_eq_of_mem _ S S'
  have h_sum : ∑ S ∈ tuplesOn ϑ (p.edges false ∪ p.edges true),
        firstPointDatum S * B (p.formMap S false y') (p.formMap S true φ) =
      B ((∑ S ∈ tuplesOn ϑ (p.edges false), columnPointDatum false 0 S • p.formMap S false) y')
        ((∑ S ∈ tuplesOn ϑ (p.edges true), columnPointDatum true 0 S • p.formMap S true) φ) := by
    rw [sum_tuplesOn_union h_disjoint, sum_comm]
    simp [h_datum, h_formMap_false, p.formMap_congr (h_glue_true _ _), mul_sum, mul_assoc,
      mul_left_comm]
  rw [show (TwoGridPath.first D.m).edges = p.edges false ∪ p.edges true from rfl, h_sum,
    transposedChain_one_true_eq_transposedChain ϑ zero_le, transposedChain_eq_sum zero_le,
      transposedChain_eq_sum zero_le,
      range_eq_Ico]
  simp only [prod_mul_distrib, LinearMap.smul_apply, map_smul, smul_eq_mul, p, mul_assoc,
    mul_left_comm]

/-! ### Invariance -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `k` be an invertible matrix modulo `gridModulus ϑ = 𝔟Q` in the level `nodeLevel` at a node
`(z, 0, i)` of the first column: the trivial subgroup for `z = false`, the kernel of reduction
modulo `𝔟` for `z = true`. Then `k` reduces to `1` under `reduceToTriangle ϑ z`, the reduction
modulo `π_M Q` for `z = false` and modulo `𝔟` for `z = true`, and for any `b` the character
`edgeChar` of the edge from `(z, 0, b)` to `(z, 0, b + 1)` is `1` at the determinant of `k`. -/
lemma map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel {ϑ : D.MFoldTwist} {z : Bool} {b i : ℕ}
    {k : GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing}
    (hk : k ∈ nodeLevel ϑ (z, 0, i)) :
    k.map (reduceToTriangle ϑ z) = 1 ∧ edgeChar ϑ (columnEdge z 0 b) k.val.det = 1 := by
  cases z
  · -- For `z = false` the level is trivial.
    simp [show k = 1 by simpa [nodeLevel] using hk]
  -- For `z = true` the character is untwisted, so it may be read at the modulus of the trivial
  -- twist, where `k` is `1`.
  replace hk : k.map (reduceToTriangle ϑ true) = 1 := by simpa [nodeLevel] using hk
  obtain ⟨k₀, rfl⟩ := reductionGL_surjective k
  have hk₀ : (D.gridModulus 1).reductionGL k₀ = 1 :=
    (Units.ext Modulus.factor_reductionGL).symm.trans hk
  -- Both sides are the value at `k₀` of the adelic character `gridChar`, in which the twist
  -- does not enter.
  have h_char : edgeChar ϑ (columnEdge true 0 b) ((gridModulus ϑ).reductionGL k₀).1.det =
      (D.gridModulus 1).charOfTamePart (gridTamePart 1 false b)
        ((D.gridModulus 1).reductionGL k₀).1.det :=
    (gridChar_det (ϑ := ϑ) false b Unit 1 k₀).symm.trans (gridChar_det (ϑ := 1) false b Unit 1 k₀)
  exact ⟨hk, by simp [h_char, hk₀]⟩

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ`, one at each node, whose
members on the first path (the nodes `(z, 0, i)`, `i ≤ D.m`) lie in `nodeLevel`: they are `1` for
`z = false` and `1` modulo `D.piM ^ D.natB` for `z = true`. Then `g` fixes `Ψ¹ = firstPointDatum`,
the indicator that each matrix of the path reduces to the standard inclusion, under the action on
functions of tuples: the matrix from `p` to `q` becomes `(g q)⁻¹ * S (p, q) * g p`, and the value
is multiplied by the product of the characters of the edges at `det (g q) / det (g p)`. -/
lemma firstPointDatum_invariant {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    (hg : ∀ z : Bool, ∀ i ≤ D.m, g (z, 0, i) ∈ nodeLevel ϑ (z, 0, i)) (S : EdgeTuple ϑ) :
    edgeCharProd g (TwoGridPath.first D.m).edges * firstPointDatum (tupleAction g S) =
      firstPointDatum S := by
  have h_char : edgeCharProd g (TwoGridPath.first D.m).edges = 1 := prod_eq_one fun e he ↦ by
    obtain ⟨z, i, hi, rfl⟩ := mem_edges_first.1 he
    simp [(map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (hg z i hi.le)).2,
      (map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (hg z (i + 1) hi)).2]
  have h_red (z : Bool) (j : ℕ) (hj : j ≤ D.m) : (g (z, 0, j)).map (reduceToTriangle ϑ z) = 1 :=
    (map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (b := 0) (hg z j hj)).1
  have h_column (z : Bool) : columnPointDatum z 0 (tupleAction g S) = columnPointDatum z 0 S := by
    refine prod_congr rfl fun i hi ↦ ?_
    replace hi : i < D.m := (mem_Ico.1 hi).2
    -- `-coe_units_inv` keeps the inverse a unit, so that the map passes through it.
    simp [edgePointDatum, tupleAction, Matrix.map_mul, -coe_units_inv,
      ← GeneralLinearGroup.val_map_apply, h_red z i hi.le, h_red z (i + 1) hi]
  simp [h_char, firstPointDatum, h_column]

/-- Let `g` be an admissible family of invertible matrices modulo `gridModulus ϑ`: it is `1` at
`(false, 0, D.m)`, is `1` modulo `D.piM ^ D.natB` at `(true, 0, D.m)`, and at `(true, a, a)` is the
block sum of `g (false, a, a)` with `1`. Then `g` fixes `Ψ⁰ = firstPathDatum ϑ` under translation
of the matrices (`tupleAction`) followed by multiplication by the product `edgeCharProd` of the
characters of the edges, because `Ψ⁰` is the sum of the translates of the indicator
`firstPointDatum` over cosets of the levels `nodeLevel`, and `g` permutes these cosets. -/
lemma firstPathDatum_invariant {ϑ : D.MFoldTwist} {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) :
    edgeCharProd g (TwoGridPath.first D.m).edges * firstPathDatum ϑ (tupleAction g S) =
      firstPathDatum ϑ S := by
  obtain ⟨hg_end, hg_diag⟩ : (∀ z : Bool, g (z, 0, D.m) ∈ nodeLevel ϑ (z, 0, D.m)) ∧
      ∀ a : ℕ, g (true, a, a) = blockInlGL (D.gridDiagEquiv a) (g (false, a, a)) := hg
  let σ : LevelCosets ϑ ≃ LevelCosets ϑ := piCongrRight fun p ↦ toPerm (g (p.1, 0, p.2))
  -- Reindex the translates by `σ`: the family of `σ x` and `g` times that of `x` differ by a
  -- family in the levels, which fixes `Ψ¹`.
  rw [firstPathDatum, firstPathDatum, mul_sum,
    ← σ.sum_comp fun y ↦ _ * firstPointDatum (tupleAction y.family S)]
  refine sum_congr rfl fun x _ ↦ ?_
  have h_coset (z : Bool) (i : ℕ) (hi : i ≤ D.m) :
      ((σ x).out (z, 0, i))⁻¹ * (g (z, 0, i) * x.out (z, 0, i)) ∈ nodeLevel ϑ (z, 0, i) := by
    obtain rfl | hi := hi.eq_or_lt
    · simp [LevelCosets.out, hg_end]
    · simp [LevelCosets.out, ← QuotientGroup.eq, σ, ← Quotient.mk_smul_out, hi]
  -- The level at `Y^0_0` is trivial, so the component at `Ỹ^0_0` is `1`.
  have h_zero : ((σ x).out (false, 0, 0))⁻¹ * (g (false, 0, 0) * x.out (false, 0, 0)) = 1 :=
    mem_bot.1 (h_coset false 0 D.m.zero_le)
  have h_level (z : Bool) (i : ℕ) (hi : i ≤ D.m) :
      ((σ x).family⁻¹ * (g * x.family)) (z, 0, i) ∈ nodeLevel ϑ (z, 0, i) := by
    by_cases h_corner : ((z, 0, i) : GridNode) = (true, 0, 0)
    · cases h_corner
      simp [LevelCosets.family, hg_diag, ← map_inv, ← map_mul, h_zero, Prod.mk_one_one]
    · simp [LevelCosets.family, h_coset z i hi, h_corner]
  rw [← firstPointDatum_invariant h_level (tupleAction (σ x).family S)]
  simp only [← mul_assoc, ← edgeCharProd_mul, ← tupleAction_mul, mul_inv_cancel, one_mul]

/-- The number of coset families `LevelCosets ϑ` is at most `edgeMatrixCountBound ϑ ^ (2 * D.m)`.
`edgeMatrixCountBound ϑ` bounds the number of matrices modulo `gridModulus ϑ` of an edge between
nodes of index at most `D.m`. -/
lemma card_levelCosets_le {ϑ : D.MFoldTwist} :
    card (LevelCosets ϑ) ≤ edgeMatrixCountBound ϑ ^ (2 * D.m) := by
  rw [Fintype.card_pi]
  refine (prod_le_pow_card univ _ (edgeMatrixCountBound ϑ) fun ⟨z, i⟩ _ ↦ ?_).trans_eq (by simp)
  calc _ ≤ card (GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing) :=
        card_le_of_surjective _ QuotientGroup.mk_surjective
    _ ≤ card (Matrix (D.NodeIndex (z, 0, i)) (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing) :=
        card_le_of_injective _ Units.val_injective
    _ ≤ edgeMatrixCountBound ϑ := card_matrix_le_edgeMatrixCountBound (by simp) (by simp)

/-- Put `m = D.m`. The function `Ψ⁰ = firstPathDatum ϑ`, the weighted sum of the translates of the
indicator `firstPointDatum`, is a path datum on the first path, the edges from `(z, 0, i)` to
`(z, 0, i + 1)` with `i < m`. Its values are sums of at most `N ^ (2 m)` roots of unity, where
`N = edgeMatrixCountBound ϑ` bounds the number of matrices modulo `gridModulus ϑ` between two nodes
with indices at most `m`. -/
lemma isPathDatum_firstPathDatum (ϑ : D.MFoldTwist) :
    IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges
      (firstPathDatum ϑ) where
  dependsOn S S' hS := by
    have h_column (x : LevelCosets ϑ) (z : Bool) : columnPointDatum z 0 (tupleAction x.family S) =
        columnPointDatum z 0 (tupleAction x.family S') :=
      columnPointDatum_congr fun i hi ↦ by
        rw [tupleAction, tupleAction, hS _ (mem_edges_first.2 ⟨z, i, (mem_Ico.1 hi).2, rfl⟩)]
    simp only [firstPathDatum, firstPointDatum, h_column]
  invariant _ := firstPathDatum_invariant
  hasLeftInv S hS e he h_vertical := by
    -- Some translate of `Ψ¹` is nonzero at `S`, and translation keeps split injectivity.
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨z, i, hi, rfl⟩ := mem_edges_first.1 he
    obtain rfl : z = false := by simpa [IsVerticalEdge] using h_vertical
    have h_false : columnPointDatum false 0 (tupleAction x.family S) ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul hx)
    obtain ⟨L, hL⟩ : HasLeftInv (tupleAction x.family S (columnEdge false 0 i)) :=
      hasLeftInv_of_edgePointDatum_ne_zero (prod_ne_zero_iff.1 h_false i (by simpa))
    refine ⟨(x.family (false, 0, i)).1 * L * (x.family (false, 0, i + 1))⁻¹.1, ?_⟩
    -- Conjugate the equation of the left inverse `L` by the matrix at `(0, i)`.
    simpa [tupleAction, Matrix.mul_assoc] using congrArg
      (fun M ↦ (x.family (false, 0, i)).1 * M * (x.family (false, 0, i))⁻¹.1) hL
  isSumOfRootsOfUnity S := by
    have h_sum : IsSumOfRootsOfUnity (card (LevelCosets ϑ) * 1) (firstPathDatum ϑ S) := .sum fun x ↦
      (isSumOfRootsOfUnity_firstPointDatum _).mul_left (isOfFinOrder_edgeCharProd _ _)
    exact h_sum.mono (by simpa using card_levelCosets_le)

/-- For a tuple `S` of matrices let `periodAt S` be the period, for the twist `ϑ` and at the real
point `gInf`, of the images under `formMap S` down the first columns of a conjugate form `y'` on
`Y_m` and a form `φ` on `Ỹ^m_0`. The sum of `periodAt` over the tuples on the first path weighted by
`Ψ⁰` is the cardinality of `LevelCosets ϑ` times the sum weighted by `Ψ¹`, because every translate
of `Ψ¹` gives the same sum. -/
lemma sum_firstPathDatum_mul {ϑ : D.MFoldTwist} (gInf : GInf D.E (D.gridSigns true 0 0 0))
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    let periodAt (S : EdgeTuple ϑ) : ℂ := diagonalPeriodForm ϑ zero_le gInf
      ((GridPath.column D.m.zero_le).formMap S false y')
      ((GridPath.column D.m.zero_le).formMap S true φ)
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges, firstPathDatum ϑ S * periodAt S =
      card (LevelCosets ϑ) * ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges,
        firstPointDatum S * periodAt S := by
  intro periodAt
  set pathEdges : Finset (GridNode × GridNode) := (TwoGridPath.first D.m).edges
  have h_end (x : LevelCosets ϑ) (z : Bool) : x.family (z, 0, D.m) = 1 := by
    simp [LevelCosets.family, LevelCosets.out, m_eq_two_mul_varrho_add_two]
  have h_diag (x : LevelCosets ϑ) :
      x.family (true, 0, 0) = blockInlGL (D.gridDiagEquiv 0) (x.family (false, 0, 0)) := by
    simp [LevelCosets.family]
  have h_period (x : LevelCosets ϑ) (S : EdgeTuple ϑ) :
      periodAt (tupleAction x.family S) = edgeCharProd x.family pathEdges * periodAt S :=
    diagonalPeriodForm_tupleAction (h_end x) (h_diag x) gInf y' φ S
  have h_translate (x : LevelCosets ϑ) : ∑ S ∈ tuplesOn ϑ pathEdges,
      edgeCharProd x.family pathEdges * firstPointDatum (tupleAction x.family S) * periodAt S =
        ∑ S ∈ tuplesOn ϑ pathEdges, firstPointDatum S * periodAt S := by
    rw [← sum_tuplesOn_tupleAction x.family fun S ↦ firstPointDatum S * periodAt S]
    simp only [h_period, mul_assoc, mul_left_comm]
  simp only [firstPathDatum, sum_mul]
  rw [sum_comm, sum_eq_card_nsmul fun x _ ↦ h_translate x, card_univ, nsmul_eq_mul]

/-- The number of coset families `LevelCosets` is the product of the indices `levelIndex` of the
levels of the nodes `(0, i)` in the grid of the `Y` and of the orders `triangleGLCard` in that of
the `Ỹ`, over `i < m`. -/
lemma card_levelCosets_eq (ϑ : D.MFoldTwist) : (card (LevelCosets ϑ) : ℂ) =
    ∏ i ∈ range D.m, levelIndex ϑ false 0 i * triangleGLCard true ϑ i := by
  have h_index (z : Bool) (i : ℕ) : (card (GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing ⧸
      nodeLevel ϑ (z, 0, i)) : ℂ) = levelIndex ϑ z 0 i := by
    rw [levelIndex, index_eq_card, Nat.card_eq_fintype_card]
  have h_true (i : ℕ) : levelIndex ϑ true 0 i = triangleGLCard true ϑ i :=
    levelIndex_eq_card_GL_untwisted (Or.inl rfl)
  rw [Fintype.card_pi, Nat.cast_prod, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  simp only [h_index, h_true, prod_range, prod_mul_distrib]

/-- Let `y'` be a conjugate form on `Y_m`, `φ` a form on `Ỹ^m_0`, and `g` a real point of the
unitary group of `Ỹ^0_0`. Move `y'` and `φ` down the first columns by the composites
`transposedChain` of transposed theta lifts, `y'` at the twist `ϑ` and `φ` at the trivial twist `1`.
The period at `g` of the images is a constant, independent of `ϑ`, times `gridPeriod` of
`Ψ⁰ = firstPathDatum` at `(ϑ, y', φ)`: the sum over the tuples `S` on the first path of `Ψ⁰ ϑ S`
times the period at `g` of the images of `y'` and `φ` under the matrices of `S`. -/
lemma exists_diagonalPeriodForm_transposedChain_eq :
    ∃ C : ℂ, ∀ (ϑ : D.MFoldTwist) (g : GInf D.E (D.gridSigns true 0 0 0))
      (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m),
      diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
          (D.transposedChain 1 true 0 φ) =
        C * gridPeriod (.first D.m) firstPathDatum g (ϑ, y', φ) := by
  choose κ hκ using (D.exists_triangleGLCard_eq_mul_levelIndex :
    ∀ j : ℕ, ∃ C : ℂ, ∀ ϑ : D.MFoldTwist, D.triangleGLCard false ϑ j = C * levelIndex ϑ false 0 j)
  refine ⟨∏ i ∈ range D.m, κ i, fun ϑ g y' φ ↦ ?_⟩
  have h_period : gridPeriod (.first D.m) firstPathDatum g (ϑ, y', φ) =
      card (LevelCosets ϑ) * ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges, firstPointDatum S *
        diagonalPeriodForm ϑ zero_le g ((GridPath.column D.m.zero_le).formMap S false y')
          ((GridPath.column D.m.zero_le).formMap S true φ) :=
    sum_firstPathDatum_mul g y' φ
  -- The period of `Ψ⁰` is the number of coset families times that of `Ψ¹`. This number is the
  -- product of the indices of the levels, and the orders for the `Y` are `κ i` times the indices.
  rw [h_period, card_levelCosets_eq, pairing_transposedChain_eq_sum]
  simp only [hκ, prod_mul_distrib, mul_assoc]

/-- Put `m = D.m`; the first path `TwoGridPath.first m` consists of the edges from `(z, 0, i)` to
`(z, 0, i + 1)` with `i < m`. There are a constant `C` and, for each `m`-fold twist `ϑ`, a path
datum `Ψ ϑ` on the first path. They satisfy the following for a conjugate form `y'` on `Y^0_m`, a
form `φ` on `Ỹ^m_0` (`GridForm true 0 m`) and a point `g` of the archimedean unitary group `GInf` of
`Ỹ^0_0`. Move `y'` and `φ` down the first columns by the composites `transposedChain` of transposed
theta lifts, `y'` at `ϑ` and `φ` at the trivial twist `1`. The period `diagonalPeriodForm` at `g` of
the images is `C` times `gridPeriod`: the sum over the tuples `S` on the first path of `Ψ ϑ S` times
the period at `g` of the images of `y'` and `φ` under the matrices of `S`. -/
lemma exists_isPathDatum_diagonalPeriodForm_eq :
    ∃ (C : ℂ) (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ), ∀ ϑ : D.MFoldTwist,
      IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ) ∧
      ∀ (g : GInf D.E (D.gridSigns true 0 0 0)) (y' : D.GridForm false 0 D.m)
        (φ : D.GridForm true 0 D.m),
        diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
            (D.transposedChain 1 true 0 φ) =
          C * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by
  obtain ⟨C, hC⟩ := exists_diagonalPeriodForm_transposedChain_eq (D := D)
  exact ⟨C, firstPathDatum, fun ϑ ↦ ⟨isPathDatum_firstPathDatum ϑ, hC ϑ⟩⟩

end GridFirstColumns

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.TriangleNorms
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orders of block triangular groups and Gram forms of chains in triangles

The group `New.parabolic (New.blockNumber j)` consists of the invertible block upper triangular
matrices whose diagonal blocks are one copy of `N` and `j` copies of `T`. Its order is
`#GL N R * (#GL T R) ^ j` times a power of `#R` whose exponent does not depend on the commutative
ring `R`.

An abstract triangle of spaces `F i n` has arrows `a t i n : F i n → F i (n + 1)` along row `i` and
`d t i n : F i (n + 1) → F (i + 1) n` down to the next row. The map `j i` embeds `V` in `F i 0`. The
arrows depend on a parameter `t : I`. An abstract relation `M c f` between functions `c : I → ℂ` and
`f : I → ℝ`, unital and multiplicative, is read "`c` has modulus `f`". For nonzero weights, weighted
chains along a row are injective on `V`. If the constants of the squares have prescribed moduli
`L r k`, the squares obey an adjoint law and the Gram forms of the first arrows are given, then the
Gram form of a full chain and the modulus of its constant are computed by induction. In the
application `F i n` is attached to the interval `[i + 1, i + n]`, the arrow `a` adds the greatest
element, and `d` stands for the adjoint of the map that adds the least element.

## Main definitions and results

* `New.exists_card_parabolic_blockNumber_eq`: the order of the group of block triangular matrices
  `New.parabolic (New.blockNumber j)`.
* `New.Exchange.IsTriangle`, `New.Exchange.weightedChain`: the conditions of a triangle; the
  weighted chain of a row.
* `New.Exchange.HasSquareModuli`: the moduli of the constants of the squares and the adjoint law.
* `New.Exchange.IsTriangle.eq_zero_of_weightedChain_eq_zero`: for nonzero weights, chains are
  injective on `V`.
* `New.Exchange.IsTriangle.exists_inner_weightedChain_eq`: for nonzero weights and under
  `HasSquareModuli`, the Gram form of a full chain is that of the product of the Gram operators
  `S t k` of the arrows `a t k 0`, times a ratio of weights and a constant of modulus `∏ L r k`.

Notions from other files:
* `New.BlockIndex N T j`, `New.blockNumber j`: the disjoint union of `N` and `j` copies of `T`, and
  the number of the block of an index (`0` on `N`, and `l` on the `l`-th copy of `T`).
* `New.compUpTo L j`: for linear maps `L i : M i → M (i + 1)`, the composite
  `L (j - 1) ∘ ⋯ ∘ L 0 : M 0 → M j`.
-/

/-! ## Order of a group of block triangular matrices -/

/-! ## Triangles of arrows: injectivity and Gram forms of chains -/

section TriangleNorms

open _root_.ComplexInnerProductSpace _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.ComplexConjugate

namespace New.Exchange

variable {I V : Type}
  {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
  [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (m : ℕ) (w : I → ℕ → ℕ) (M : (I → ℂ) → (I → ℝ) → Prop) (L : ℕ → ℕ → I → ℝ)
  (a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1))
  (d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n) (j : ∀ i : ℕ, V →ₗᵢ[ℂ] F i 0)

lemma weightedChain_succ_apply (t : I) (i n : ℕ) (y : F i 0) :
    weightedChain w a t i (n + 1) y = (w t n : ℂ) • a t i n (weightedChain w a t i n y) :=
  rfl

end New.Exchange

end TriangleNorms
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.FirstPath
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The maps `Θ^♭` and `res^♭`, and the first path

The first path consists of the spaces `Ỹ^m_0, …, Ỹ^0_0` and `Y₀, …, Y_m`, which are hermitian spaces
over the CM field `D.E`. These are the nodes `(z, 0, i)`, the first columns of the two grids:
`(false, 0, i)` is `Y_i` and `(true, 0, i)` is `Ỹ^i_0`. The iterated transposed lifts
`New.Data.transposedChain` along such a column are the transposes of the chain of theta lifts
`New.Exchange.weightedChain`. In the grid of the `Ỹ` the composite of all `m` of them is
`Θ^♭ = D.transposedChain 1 true 0`. The letter `ϑ` stands for an `m`-fold twist (`D.MFoldTwist`): a
tame character whose powers up to the `m`-th are non-trivial at each place of its modulus `Q`.

Notions from other files:
* `New.Data.GridForm` and `New.Data.TriangleForm`: in the grid of the `Y` (the Boolean `false`) the
  conjugate forms and the forms at a node; in the grid of the `Ỹ` (the Boolean `true`) the forms and
  the conjugate forms.
* `New.Data.triangleModulus`: the modulus of the point data along the first column of a grid. It is
  `𝔪₀ = π_M Q` for the `Y` and `𝔟 = π_M ^ b` for the `Ỹ`, with `π_M = D.piM`.
* `New.Data.triangleGLCard`: the index `n_𝔪₀(Y_i)` or `n_𝔟(Ỹ^i_0)` of the level of that modulus.
  Each lift and each transposed lift along the column is multiplied by the index of its smaller
  space; for the `Ỹ` these factors are constants.
* `New.Data.principalForms`: the forms of the level `J_M = D.chosenLevel`, here on `Y₀`.
* `New.Data.lowerChainUpTo`: the chain of twisted lifts from `Y₀` to `Y_j`; for `j = m` it is `Θ_ϑ`.

## Main definitions and results

* `New.Data.eq_zero_of_weightedChain_triangleLift_eq_zero`,
  `New.Data.gridLevelForms_eq_map_transposedChain`: the chain of the `Ỹ` is injective on level `𝔟`,
  and its transpose `Θ^♭` is onto that level.
* `New.Data.IsFlatRestriction`: the map `res^♭`, given by its pairings;
  `New.Data.exists_isFlatRestriction_range_eq_top`: at a suitable real point it is onto.
* `New.Data.exists_isPathDatum_integral_eq`: the pairing with the lifts of a restriction is a
  constant multiple of a period of path data on the first path.

## Relation to the literature

See `New.Determinant.AuxiliaryForms.DeepLevelVanishing` for related work.
-/

namespace New.Data

/-! ## Transposes of the chains of lifts, and surjectivity of `Θ^♭` -/

section DescentOnto

open _root_.GRHReadable.New.Space _root_.Submodule _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Modulus

variable {P : Parameters} (D : Data P)

/-- Grid `z` is the grid of the `Y` for `z = false` and that of the `Ỹ` for `z = true`; its first
column has the nodes `0, …, m`. Let `χ = gridChar ϑ (!z) i n'` be the idele class character of
`U(1)` attached to the edge between the nodes `i` and `i + 1` of this column. It carries the twist
`ϑ ^ (i + 1)` for the `Y` and no twist for the `Ỹ`; the type `n'` enters only through the exponent
of the restriction `upsilonU1` to `U(1)` of the splitting character of the Weil representation.
Then `χ` is trivial on the determinant `detFin s u` of every finite integral point `u` of a unitary
group that is trivial modulo `triangleModulus z ϑ`, the ideal `π_M Q` for the `Y` and
`π_M ^ D.natB` for the `Ỹ`. The signs `s` are those of the hermitian form at the infinite places
and do not matter at the finite ones. -/
lemma gridChar_detFin_eq_one (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ) (n' : Type) [Fintype n']
    {n : Type} [Fintype n] [DecidableEq n] (s : n → ℤˣ) {u : stdLevel D.E n}
    (hu : (triangleModulus z ϑ).reductionGL u = 1) :
    (gridChar ϑ (!z) i n').val (detFin s u.val) = 1 := by
  -- The tame part is trivial outside the modulus, so the value depends only on `u` modulo it.
  have h_unramified (w : FinPlace D.E) (hw : w ∉ (triangleModulus z ϑ).places) :
      gridTamePart ϑ (!z) i w = 1 := by
    -- The places of the modulus are the chosen and twist places, outside which the part is trivial.
    cases z <;> rw [Rows.places_levelModulus] at hw
    · exact (D.descentPair (ϑ.pow (i + 1)) (i + 1)).tame_eq_one w hw
    · exact (D.descentPair .one (i + 1)).tame_eq_one w hw
  have h_value : ((gridChar ϑ (!z) i n').val (detFin s u.val) : ℂ) =
      (triangleModulus z ϑ).charOfTamePart (gridTamePart ϑ (!z) i)
        ((triangleModulus z ϑ).reductionGL u).val.det :=
    (gridChar_hasWeight ϑ (!z) i n').apply_det_eq_charOfTamePart h_unramified u
  ext
  simp [h_value, hu]

/-- Let `S` and `T` be the hermitian spaces `D.gridSpace 0 z 0 i` and `D.gridSpace 0 z 0 (i + 1)` at
the nodes `i` and `i + 1` of the first column of the grid of the `Y` (`z = false`) or of the `Ỹ`
(`z = true`); the first argument `0`, the offset, selects the grids themselves. The product of their
adelic unitary groups acts on the data on `Hom(S, T)` by `New.pairWeil`, the Weil representation
times the characters `gridChar` of the edge on the two determinants. A pair `(u, u')` of finite
integral points that are trivial modulo the ideal `𝔫 = triangleModulus z ϑ` fixes the datum
`New.modDatum S T 𝔫 Ψ v`. This is the product of `v` at the infinite places, a vector of the Fock
model for the signs of `Hom(S, T)`, the function `Ψ` of matrices modulo `𝔫` at the places of `𝔫`,
and the vacuum elsewhere. -/
lemma pairWeil_gridChar_modDatum_eq_self (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    {u : stdLevel D.E (D.GridIndex z 0 i)} (hu : (triangleModulus z ϑ).reductionGL u = 1)
    {u' : stdLevel D.E (D.GridIndex z 0 (i + 1))} (hu' : (triangleModulus z ϑ).reductionGL u' = 1)
    (Ψ : Matrix (D.GridIndex z 0 (i + 1)) (D.GridIndex z 0 i) (triangleModulus z ϑ).ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model
      (Fock.realHeisenberg
        (realSigns D.E (homSigns (D.gridSigns z 0 0 i) (D.gridSigns z 0 0 (i + 1)))))) :
    pairWeil (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1))
        (gridChar ϑ (!z) i (D.GridIndex z 0 i)) (gridChar ϑ (!z) i (D.GridIndex z 0 (i + 1)))
        ((1, u.val), 1, u'.val)
        (modDatum (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1)) (triangleModulus z ϑ) Ψ v) =
      modDatum (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1)) (triangleModulus z ϑ) Ψ v := by
  -- The pair acts through its reduction modulo the modulus and through the two characters.
  rw [pairWeil_modDatum_stdLevel, D.gridChar_detFin_eq_one z ϑ i _ _ hu,
    D.gridChar_detFin_eq_one z ϑ i _ _ hu', hu, hu']
  simp

/-- Let `φ` be an element of `GridForm z 0 D.m`: a conjugate form on `Y_m` for `z = false`, a form
on `Ỹ^m_0` for `z = true`. For a node `i < m` of that column, `transposedChain ϑ z i φ` is the image
of `φ` at the node `i` under the composite of the transposed theta lifts between neighbouring nodes,
a form with the weight `gridKernel z 0 i true`. Right translation `formRep` by a finite integral
point `u` that is trivial modulo `triangleModulus z ϑ` fixes this image. -/
lemma formRep_transposedChain_eq_self (z : Bool) (ϑ : D.MFoldTwist) {i : ℕ} (hi_lt : i < D.m)
    (φ : D.GridForm z 0 D.m) (u : stdLevel D.E (D.GridIndex z 0 i))
    (hu : (triangleModulus z ϑ).reductionGL u = 1) :
    (D.gridSpace 0 z 0 i).formRep (D.gridKernel z 0 i true) u.val (transposedChain ϑ z i φ) =
      transposedChain ϑ z i φ := by
  -- The last transposed lift has a datum that `(u, 1)` fixes.
  have h_pointLift_fixed (x : D.GridForm z 0 (i + 1)) :
      (D.gridSpace 0 z 0 i).formRep (D.gridKernel z 0 i true) u.val (pointTransposedLift ϑ z i x) =
        pointTransposedLift ϑ z i x := by
    obtain ⟨-, h_arrow⟩ := (isEdgeFamily_grid_succ_right (z := z) id zero_le hi_lt).isArrow_modDatum
      (i := ϑ) (S := D.gridSpace 0 z 0 i) (T := D.gridSpace 0 z 0 (i + 1))
      (Ψ := Exchange.pointDatum (triangleModulus z ϑ).ResidueRing)
    let transposedLift : D.GridForm z 0 (i + 1) →ₗ[ℂ] D.GridForm z 0 i :=
      Exchange.modTransposedLift (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1))
        (gridChar ϑ (!z) i)
        (D.gridHarmonic 0 false (!z) i z 0 i 0 (i + 1))
        (Exchange.pointDatum (triangleModulus z ϑ).ResidueRing)
        (D.gridKernel z 0 (i + 1) true) (D.gridKernel z 0 i true)
    -- As `(u, 1)` fixes the datum, `u` fixes every transposed lift.
    have h_datum := D.pairWeil_gridChar_modDatum_eq_self z ϑ i hu (u' := 1) (map_one _)
    have h_law : (D.gridSpace 0 z 0 i).formRep (D.gridKernel z 0 i true) u.val (transposedLift x) =
        transposedLift x := by
      simpa using! h_arrow.formRep_formLift_of_eq_smul (c := 1)
        ((h_datum _ _).trans (one_smul ℂ _).symm) x
    have h_weight :
        pointTransposedLift ϑ z i x = (triangleGLCard z ϑ i : ℂ) • transposedLift x := rfl
    rw [h_weight, map_smul, h_law]
  rw [transposedChain_of_lt ϑ hi_lt, LinearMap.comp_apply, h_pointLift_fixed]

/-- For a node `i ≤ m`, let `U` be the image of `y` under the weighted chain of the `i` theta lifts
`triangleLift`, the one from the node `b` multiplied by `triangleGLCard z ϑ b`, the index at `b` of
the level of modulus `triangleModulus z ϑ`. Let `T b = transposedChain ϑ z b` be the composite of
the transposed lifts, equally weighted, from the node `m` to the node `b`; it acts on `φ`, which has
the conjugate weight to that of `y`. Then `∫ T i φ * U = ∫ T 0 φ * y`, each integral over the adelic
unitary group `New.G` of the node with its measure `quotMeasure` on the automorphic quotient. -/
lemma integral_transposedChain_mul_weightedChain (z : Bool) (ϑ : D.MFoldTwist) {i : ℕ}
    (hi_le : i ≤ D.m) (y : D.TriangleForm z 0 0) (φ : D.GridForm z 0 D.m) :
    ∫ g : New.G D.E (D.gridSigns z 0 0 i),
        transposedChain ϑ z i φ g *
          Exchange.weightedChain (D.triangleGLCard z) (D.triangleLift z) ϑ 0 i y g
        ∂(D.gridSpace 0 z 0 i).quotMeasure =
      ∫ g : New.G D.E (D.gridSigns z 0 0 0), transposedChain ϑ z 0 φ g * y g
        ∂(D.gridSpace 0 z 0 0).quotMeasure := by
  -- Induction on `i`; the step uses the edge from node `i` to node `i + 1`.
  induction i with
  | zero => rfl
  | succ i ih => ?_
  obtain ⟨h_lift, h_transposed⟩ :=
    (isEdgeFamily_grid_succ_right (z := z) id zero_le hi_le).isArrow_modDatum
      (i := ϑ) (S := D.gridSpace 0 z 0 i) (T := D.gridSpace 0 z 0 (i + 1))
      (Ψ := Exchange.pointDatum (triangleModulus z ϑ).ResidueRing)
  -- The lift and the transposed lift along the edge carry the same weight.
  have h_transpose (x : D.GridForm z 0 (i + 1)) (w : D.TriangleForm z 0 i) :
      ∫ g, x g * ((triangleGLCard z ϑ i : ℂ) • D.triangleLift z ϑ 0 i w) g
          ∂(D.gridSpace 0 z 0 (i + 1)).quotMeasure =
        ∫ g, pointTransposedLift ϑ z i x g * w g ∂(D.gridSpace 0 z 0 i).quotMeasure := by
    -- Move the weight inside the lift, transpose, and regroup it with the transposed lift.
    rw [← map_smul]
    refine (h_lift.integral_mul_formLift_swap h_transposed
      ((triangleGLCard z ϑ i : ℂ) • w) x).trans ?_
    congr 1 with g
    exact mul_right_comm (triangleGLCard z ϑ i : ℂ) (w g) _
  rw [Exchange.weightedChain_succ_apply, h_transpose, ← ih (Nat.le_of_succ_le hi_le),
    transposedChain_of_lt ϑ hi_le, LinearMap.comp_apply]

end DescentOnto

/-!
## The first path

Restrictions of forms that come from the definite space `Ỹ^m_0` reach every form of level `J_M` on
`Y₀`, and the pairing with the chain of lifts of such a restriction is a period of path data on the
first path.
-/

section FirstPath

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space _root_.Submodule

variable {P : Parameters} (D : Data P)

variable {D} in
/-- Let `r` be a restriction map at `g` (`IsFlatRestriction`): it sends a form `φ` of level `𝔟` on
`Ỹ^m_0` to the form on `Y₀` with the Petersson products of `h ↦ (Θ^♭ φ) (h g)`. Let `y'` be in
`GridForm false 0 D.m`, a form on `Y_m` of the conjugate weight, and `ϑ` an `m`-fold twist. Then the
integral of `y'` times `lowerChainUpTo` of `r φ`, its image under the theta lifts twisted by `ϑ` and
weighted by level indices, is the period `diagonalPeriodForm` at `g`: the integral over `U(Y₀)` of
`y'Lift h * (Θ^♭ φ) (h g)`, where `y'Lift = transposedChain ϑ false 0 y'`. -/
lemma IsFlatRestriction.integral_lowerChainUpTo {g : GInf D.E (D.gridSigns true 0 0 0)}
    {r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)} (hr : IsFlatRestriction g r)
    (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m) :
    ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
      diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
        (D.transposedChain 1 true 0 φ) := by
  -- Transpose to `Y₀`; against the transposed lift `y'Lift` of `y'`, of level `𝔪₀`, one may
  -- replace `r φ` by the restriction of `Θ^♭ φ`.
  let y'Lift : D.GridForm false 0 0 := transposedChain ϑ false 0 y'
  let y'Lift_conj : (D.gridSpace 0 false 0 0).Form (D.gridKernel false 0 0 false) :=
    conjForm (isConjKernelPair_gridKernel (by simp) true).2 y'Lift
  have h_level : y'Lift_conj ∈
      levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false))
        (levelY ϑ 0) := by
    refine mem_levelSpace_formRep_iff.2 fun k hk x ↦ ?_
    have h_fix :
        (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 true) k y'Lift = y'Lift :=
      D.formRep_transposedChain_eq_self false ϑ (Nat.pos_of_neZero D.m) y' ⟨k, (mem_levelOf.1 hk).1⟩
        ((LevelPlaces.ker_reductionGL_eq _).ge (mem_levelOf.1 hk).2)
    exact congrArg (fun F : D.GridForm false 0 0 ↦ star (F x)) h_fix
  have h_restrict :
      ∫ x, y'Lift x * (r φ).1 x ∂(D.spaceY 0).quotMeasure =
        diagonalPeriodForm ϑ zero_le g y'Lift (D.transposedChain 1 true 0 φ) := by
    simpa [y'Lift_conj, petersson, periodPairing] using! hr φ ϑ y'Lift_conj h_level
  -- The chain of lifts is `weightedChain` with the weight written as the order of a group.
  have h_chain : D.lowerChainUpTo ϑ D.m (r φ) =
      weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m (r φ).1 := by
    simp +unfoldPartialApp [liftY, lowerChainUpTo, ← LevelPlaces.card_GL_levelModulus]
    rfl
  -- By transposition the left side is `∫ y'Lift x * r φ x`.
  refine Eq.trans ?_ h_restrict
  simpa [transposedChain_self, h_chain] using!
    D.integral_transposedChain_mul_weightedChain false ϑ le_rfl (r φ).1 y'

/-- The twisted edges are those that carry a power of the twist `ϑ` (`IsVerticalEdge`). There are
functions `Ψ ϑ`, one for each twist `ϑ`, of tuples `EdgeTuple ϑ` and a constant `α` as follows.
* `Ψ ϑ` is a path datum (`IsPathDatum`) on the first path: a function of the matrices on its edges,
  invariant up to the edge characters under admissible families of group elements at the nodes, zero
  unless those on twisted edges have left inverses, with values sums of at most
  `edgeMatrixCountBound ϑ ^ (2 * D.m)` roots of unity.
* Whenever `r` is a restriction map at `g`, the pairing of a conjugate form `y'` on `Y_m` with the
  chain `lowerChainUpTo` of theta lifts of `r φ` is `α` times `gridPeriod`: the sum over the tuples
  `S` on the path of `Ψ ϑ S` times the period `diagonalPeriodForm` at `g` of the images of `y'` and
  `φ` under the transposed lifts with the matrices of `S` along the two halves. -/
lemma exists_isPathDatum_integral_eq :
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist,
        IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ)) ∧
      ∃ α : ℂ, ∀ (g : GInf D.E (D.gridSigns true 0 0 0))
        (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)), IsFlatRestriction g r →
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            α * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by
  obtain ⟨α, Ψ, hΨ⟩ := exists_isPathDatum_diagonalPeriodForm_eq (D := D)
  exact ⟨Ψ, fun ϑ ↦ (hΨ ϑ).1, α, fun g r hr ϑ y' φ ↦
    (hr.integral_lowerChainUpTo ϑ y' φ).trans ((hΨ ϑ).2 g y' φ)⟩

/-- There are functions `Ψ ϑ`, one for each twist `ϑ`, of tuples `EdgeTuple ϑ`, a real point `g`, a
constant `α` and a map `r` from the forms of level `𝔟` on `Ỹ^m_0` onto the forms on `Y₀` of level
`J_M` as follows.
* `Ψ ϑ` is a path datum (`IsPathDatum`) on the first path: a function of the matrices on its edges,
  invariant up to the edge characters under admissible families of group elements at the nodes, zero
  unless those on twisted edges have left inverses, with values sums of at most
  `edgeMatrixCountBound ϑ ^ (2 * D.m)` roots of unity.
* The pairing of a conjugate form `y'` on `Y_m` with the chain `lowerChainUpTo` of theta lifts of
  `r φ` is `α` times `gridPeriod`: the sum over the tuples `S` on the path of `Ψ ϑ S` times the
  period `diagonalPeriodForm` at `g` of the images of `y'` and `φ` under the transposed lifts with
  the matrices of `S` along the two halves. -/
lemma exists_isPathDatum_first :
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist,
        IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ)) ∧
      ∃ (g : GInf D.E (D.gridSigns true 0 0 0)) (α : ℂ)
        (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            α * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by
  obtain ⟨Ψ, hΨ, α, h_period⟩ := D.exists_isPathDatum_integral_eq
  obtain ⟨g, r, hr, h_onto⟩ := D.exists_isFlatRestriction_range_eq_top
  exact ⟨Ψ, hΨ, g, α, r, h_onto, h_period g r hr⟩

end FirstPath

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.LastPath
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The branching pairing and the periods on the last path

On the last path all spaces are positive definite. Forms are read as algebraic forms on the groups
`New.stdSpace`, and theta lifts become algebraic. Branching from `GL (n + 1)` to `GL n` for
interlacing parameters is an integral pairing with explicit bounds, so a period over the smaller
definite group is a constant times an integral of this pairing over the finite points. This gives
the finite sum `Ξ = New.Data.lastPathPeriod` to which all periods on the last path are proportional.
This is part of the construction of spanning forms on `U(Y_0)` with integral twisted lifts and
bounded conjugates; the denominators and the conjugates of `Ξ` are bounded in
`New.Determinant.AuxiliaryForms.SpanningForms`. The prefix `lastPath` of a name refers to the
last path, which consists of the edges between the nodes `(z, j, m)`, `j ≤ m`.

## Main definitions and results

* `New.Exchange.IsBranchingPairing`: an integer matrix whose pairing is equivariant for block
  matrices, is bounded, and computes the period of two algebraic forms over the smaller definite
  group as a constant times the integral of the pairing of their values at finite points.
* `New.Exchange.exists_isBranchingPairing`: such a matrix exists. It is the branching matrix of
  `New.exists_branching_matrix` followed by the duality of `New.exists_isDualPairing_of_isHCParam`.
* `New.Data.exists_lastPathPeriod_mem_smul_norm_le`: for a path datum, `Ξ` is a sum of a controlled
  number of terms, each with the bound that holds for the pairings of the vectors reached by the
  lifts.
* `New.Data.isProportional_lastPathPeriod`: every period on the last path is a constant times `Ξ`
  divided by the index of the level `J(𝔪₀)` on `Y_m`, which differs from the index of `J(𝔪)` by a
  constant factor.

Notions from other files:
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order; `κ` counts the columns of each height and `e` is the exponent of the determinant.
* `New.ofAlgForm`: the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩ on the adelic group attached to an
  algebraic form φ, with v⁺ = `New.highestVector` for the parameter.
* `New.classIntegral`: the integral over Γ \ G of a smooth left Γ-invariant function, for the Haar
  measure that gives the level K volume 1, written as a sum over classes.
* `New.StdClasses`: the double cosets of G_f by its rational points on the left and a level K on
  the right.
* `New.Data`: the admissible data `D` for the fixed parameters `P`. They give the CM field `D.E`,
  its infinite places `D.Φ` and the number `m = D.m` of lifts in the chain.
* `New.Data.gridSpace`: the Hermitian space at the node `(z, i, j)`, for the offset `0`. It is
  `Y^i_j` if `z = false` and `Ỹ^j_i` if `z = true`, and `Y_j = Y^0_j`.
* Moduli of a twist `ϑ` with places `Q`, where `ϖ = D.piM` and `b = D.natB`: `𝔪 = ϖ ^ b Q`
  (`New.Data.gridModulus`), `𝔪₀ = ϖ Q` and `𝔟 = ϖ ^ b` (`New.Data.triangleModulus`). The level
  `J(𝔞)` consists of the integral finite points that reduce to `1` modulo `𝔞`.
-/

noncomputable section

/-! ## Branching pairing of interlacing weights of GL(n+1) and GL(n) -/

namespace New.Data

/-!
## The last path: weights, levels, kernels and the finite sum

On the last path all spaces are positive definite. Its two halves run through the nodes `(z, j, m)`,
`j ≤ m`, which are the spaces `Y^j_m` and `Ỹ^m_j`.
-/

section LastPathDefs

open _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Exchange _root_.GRHReadable.Matrix _root_.Matrix

variable {P : Parameters} (D : Data P) (z : Bool) (j : ℕ)

/-- The matrix `lastPathBranching` is a branching pairing for the weights and parameters at the
nodes `(true, m, m)` and `(false, m, m)`. -/
lemma isBranchingPairing_lastPathBranching :
    IsBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
      (D.lastPathDetExp true D.m)
      (D.lastPathDetExp false D.m)
      (D.gridParam false 0 D.m D.m) (-D.gridParam true 0 D.m D.m) D.lastPathBranching :=
  (exists_isBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
    (D.gridSigns_eq_one le_rfl)
    (D.isHCParam_lastPathColumns true le_rfl) (D.isHCParam_lastPathColumns false le_rfl)
    D.gridParam_interlace).choose_spec

/-- The period at `(m, m)`. For a real point `g` of `Ỹ^m_m` there is a constant `c` with the
following property. Read algebraic forms `η`, `φ` as functions on the adelic groups by `ofAlgForm`.
The integral of `η(x) φ(diag (x, u) g)` over the adelic quotient of a standard space `V` of the rank
of `Y^m_m` is `c` over the index of the level `K` times the integral (`classIntegral`) of the
branching pairing of `η(h)` and `φ(diag (h, u))` over the finite points `h` modulo the rational
points. -/
lemma exists_integral_eq_lastPathPairing (g : GInf D.E (D.gridSigns true 0 D.m D.m)) :
    ∃ c : ℂ,
      ∀ (V : Space D.E (D.LastPathIndex false D.m) (D.gridSigns false 0 D.m D.m)) [V.IsStd]
        (η : D.LastPathForm false D.m) (φ : D.LastPathForm true D.m) (u : Gf D.E Unit)
        (K : Subgroup (Gf D.E (D.LastPathIndex false D.m))) [IsLevel K],
      ∫ x : New.G D.E (D.gridSigns false 0 D.m D.m),
        ofAlgForm (-D.gridParam false 0 D.m D.m) (D.gridSigns false 0 D.m D.m) η x *
          ofAlgForm (-D.gridParam true 0 D.m D.m) (D.gridSigns true 0 D.m D.m) φ
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (G.sum (x, 1, u)) *
              (g, 1)) ∂V.quotMeasure =
        c / stdLevelIndex K *
          classIntegral stdRatPoints K fun h : Gf D.E (D.LastPathIndex false D.m) ↦
            D.lastPathPairing (η.val h) (φ.val (U.block (D.gridDiagEquiv D.m) (h, u))) :=
  D.isBranchingPairing_lastPathBranching.exists_integral_eq g

end LastPathDefs

/-!
## The last path: the sum over classes

The invariance of a path datum makes the integrand of the sum `Ξ = lastPathPeriod` invariant under
the levels, in each variable. These levels are sufficiently small, so `Ξ` is a plain sum over tuples
of classes.
-/

/-!
## The last path: the periods

On the last path the lifts are multiples of algebraic lifts, and the period over `U(Y^m_m)` is a
multiple of the branching pairing.
-/

section LastPathPeriods

open _root_.GRHReadable.New.Space _root_.Fintype _root_.GRHReadable.New.Modulus

variable {P : Parameters} (D : Data P)

/-- Let `D` be admissible data with `m = D.m` lifts, let `z` be a half of the last path, through
the nodes `(z, i, m)`, and let `j ≤ m`. Here `GridPath.row m j` is the path along the first `j`
edges of this half, from the node `(z, 0, m)` to `(z, j, m)`, and its map `formMap` is the composite
of the theta lifts along these edges, for the data given by a tuple `S` of matrices on the
edges. There is a constant `c` such that, for every twist `ϑ`, tuple `S` and form `F` at
`(z, 0, m)`, the function of the lifted form is that given by `ofAlgForm` from `c` times the ratio
of the indices of the levels at the two ends (`levelIndex`) times the algebraic chain of lifts
`lastPathChain S z j F`. -/
theorem exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain (D : Data P) (z : Bool) {j : ℕ}
    (hj : j ≤ D.m) :
    ∃ c : ℂ, ∀ (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m),
      ((GridPath.row D.m j).formMap S z F).val =
        ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m)
          ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F) := by
  -- Each edge multiplies the lift by a constant over the index of the level at its lower end, and
  -- the index at its upper end does not depend on `ϑ`.
  induction j with
  | zero =>
    -- No lift is made, and `F` is recovered from its algebraic form by `ofAlgForm`.
    refine ⟨1, fun ϑ S F ↦ ?_⟩
    suffices h_form :
        F.val = ofAlgForm (-D.gridParam z 0 0 D.m) (D.gridSigns z 0 0 D.m)
          (lastPathChain S z 0 F) by
      simpa [GridPath.row, GridPath.formMap, Subgroup.index_ne_zero_of_finite] using h_form
    -- By definition `lastPathChain S z 0 F` is the algebraic form of `F`.
    exact (ofAlgForm_toAlgForm (D.isHCParam_lastPathColumns z hj) F).symm
  | succ j ih =>
    have hj_le : j ≤ D.m := Nat.le_of_succ_le hj
    obtain ⟨c, hc⟩ := ih hj_le
    obtain ⟨β, hβ⟩ := exists_lift_ofAlgForm_eq_smul
      (D.isHCParam_lastPathColumns z hj_le) (D.isHCParam_lastPathColumns z hj)
      (D.isLiftWeight_lastPathColumns z j) (c := 1 * P.jetScale D.towerExp) (by simp)
    -- `s` is the factor of the vacuum in `lastPathEdgeDatum`.
    let s : ℂ :=
      P.vacuumScale D.towerExp ^ card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j)
    refine ⟨β * c / s / D.levelIndex 1 z (j + 1) D.m, fun ϑ S F ↦ ?_⟩
    -- `f` is the datum of the last edge without the factor `s`, and `T` its algebraic lift.
    let f : D.LastPathFiniteDatum z j :=
      vacuumDatum (stdSpace D.E (D.LastPathIndex z j)) (stdSpace D.E (D.LastPathIndex z (j + 1)))
        (gridModulus ϑ) (Pi.single (S (rowEdge z j D.m)) 1)
    let T : D.LastPathForm z j →ₗ[ℂ] D.LastPathForm z (j + 1) := (lastPathKernel ϑ z j).lift f
    have h_chain : lastPathChain S z (j + 1) F = s • T (lastPathChain S z j F) := by
      change (lastPathKernel ϑ z j).lift (s • f) (lastPathChain S z j F) =
        s • T (lastPathChain S z j F)
      rw [map_smul, LinearMap.smul_apply]
    -- The last edge is a theta lift between standard definite spaces. So it is `β` over the index
    -- of the level, times the algebraic lift.
    have h_edge (y : D.GridForm z j D.m) (φ : D.LastPathForm z j)
        (hy : y.val = ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m) φ) :
        (liftMove (S (rowEdge z j D.m)) y).val = (β / stdLevelIndex (lastPathLevel ϑ z j)) •
          ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m) (T φ) := by
      refine ((isEdgeFamily_grid_succ_left id hj le_rfl).isArrow_modDatum.1.coe_formLift y).trans ?_
      rw [hy, gridHarmonic, D.gridWeight_eq_lastPathDetExp z j]
      -- Replace both spaces by `stdSpace`, where `hβ` applies.
      refine isStd_gridSpace_last.std_induction ?_
      refine isStd_gridSpace_last.std_induction ?_
      exact hβ (gridChar_hasWeight_lastPathDetExp ϑ z j)
        (gridChar_hasWeight ϑ z j (D.LastPathIndex z (j + 1))) (lastPathLevel ϑ z j) f φ
    -- Compare the constants.
    have h_lower : (stdLevelIndex (lastPathLevel ϑ z j) : ℂ) = levelIndex ϑ z j D.m :=
      congrArg Nat.cast stdLevelIndex_levelOfSubgroup
    have h_upper : levelIndex ϑ z (j + 1) D.m = D.levelIndex 1 z (j + 1) D.m := by
      rw [levelIndex_eq_card_GL_untwisted (.inr j.succ_ne_zero),
        levelIndex_eq_card_GL_untwisted (.inr j.succ_ne_zero)]
    have h_const : β / levelIndex ϑ z j D.m * (c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) =
        β * c / s / D.levelIndex 1 z (j + 1) D.m * levelIndex ϑ z (j + 1) D.m /
          levelIndex ϑ z 0 D.m * s := by
      have hs : s ≠ 0 := by simp [s]
      have h_index (ϑ' : D.MFoldTwist) (i : ℕ) : levelIndex ϑ' z i D.m ≠ 0 :=
        Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
      rw [h_upper]
      field_simp [h_index]
    calc ((GridPath.row D.m (j + 1)).formMap S z F).val
        = (liftMove (S (rowEdge z j D.m)) ((GridPath.row D.m j).formMap S z F)).val := rfl
      _ = (β / stdLevelIndex (lastPathLevel ϑ z j)) •
            ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m)
              (T ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F)) :=
          h_edge _ _ (hc ϑ S F)
      _ = _ := by
          rw [h_lower, h_chain, map_smul T, map_smul, smul_smul, h_const, smul_smul, map_smul]

/-- Let `Ψ` be a family of functions on edge tuples, one for each twist. At each real point `g`
there is a number `β` such that, for every twist `ϑ`, conjugate form `y` on `Y_m` and form `φ` on
`Ỹ^m_0`, the period of `Ψ` on the last path at `g` is `β` times the sum `lastPathPeriod (Ψ ϑ)` at
`(y, φ)` divided by `triangleGLCard false ϑ m`. This last number is the order of the general linear
group of the rank of `Y_m` modulo `𝔪₀ = ϖ Q`, with `ϖ = D.piM` and `Q` the product of the places of
`ϑ`. -/
theorem isProportional_lastPathPeriod (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ) :
    IsProportional (.last D.m) Ψ fun ((ϑ, y, φ) : D.PeriodTriple) ↦
      lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m := by
  intro g
  have h_chain (z : Bool) : ∃ c : ℂ,
      ∀ (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m),
        ((GridPath.row D.m D.m).formMap S z F).1 =
          ofAlgForm (-D.gridParam z 0 D.m D.m) (D.gridSigns z 0 D.m D.m)
            ((c * levelIndex ϑ z D.m D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z D.m F) :=
    D.exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain z le_rfl
  choose c hc using h_chain
  obtain ⟨β, hβ⟩ := D.exists_integral_eq_lastPathPairing g
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∀ ϑ : D.MFoldTwist,
      D.triangleGLCard false ϑ D.m = κ * levelIndex ϑ false 0 D.m :=
    D.exists_triangleGLCard_eq_mul_levelIndex D.m
  let γ : ℂ := β * (∏ z : Bool, c z) * D.levelIndex 1 true D.m D.m / D.levelIndex 1 true 0 D.m
  refine ⟨γ * κ, fun ⟨ϑ, y, φ⟩ ↦ ?_⟩
  -- Compare the two sides for each tuple `S`; `I S` is its term of `Ξ` without the factor `Ψ S`.
  let I (S : EdgeTuple ϑ) : ℂ := classIntegral stdRatPoints (lastPathLevel ϑ false D.m) fun h ↦
    D.lastPathPairing ((lastPathChain S false D.m y).1 h)
      ((lastPathChain S true D.m φ).1 (lastPathBlockPoint ϑ h))
  have h_term (S : EdgeTuple ϑ) :
      diagonalPeriodForm ϑ le_rfl g ((GridPath.row D.m D.m).formMap S false y)
          ((GridPath.row D.m D.m).formMap S true φ) = γ / levelIndex ϑ false 0 D.m * I S := by
    suffices h_integral : ∫ x : New.G D.E (D.gridSigns false 0 D.m D.m),
        ((GridPath.row D.m D.m).formMap S false y).1 x *
          ((GridPath.row D.m D.m).formMap S true φ).1
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (.sum (x, 1, (gridModulus ϑ).flipScalar ^ D.m)) *
              ((g, 1) : New.G D.E (D.gridSigns true 0 D.m D.m)))
          ∂(D.gridSpace 0 false D.m D.m).quotMeasure = γ / levelIndex ϑ false 0 D.m * I S by
      simpa [periodPairing] using h_integral
    -- `erw`, as the grid spaces at `(m, m)` agree with those of `hc` and `hβ` by definition.
    erw [hc, hc, hβ _ _ _ _ (lastPathLevel ϑ false D.m)]
    -- The index at `Y^m_m` cancels, and those in the grid of the `Ỹ` do not depend on the twist.
    simp [I, γ, lastPathLevel, stdLevelIndex_levelOfSubgroup, levelIndex_eq_card_GL_untwisted,
      lastPathBlockPoint]
    field_simp [Subgroup.index_ne_zero_of_finite]
  -- The index of the level on `Y_m` and `triangleGLCard` differ by the constant `κ`.
  have h_index : γ / levelIndex ϑ false 0 D.m = γ * κ / triangleGLCard false ϑ D.m := by
    have h_order_ne : (triangleGLCard false ϑ D.m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    have hκ_ne : κ ≠ 0 := left_ne_zero_of_mul (by rwa [← hκ ϑ])
    rw [hκ ϑ, mul_comm γ κ, mul_div_mul_left _ _ hκ_ne]
  change gridPeriod (.last D.m) Ψ g (ϑ, y, φ) =
    γ * κ * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m)
  rw [mul_div_assoc', ← div_mul_eq_mul_div, ← h_index, gridPeriod, lastPathPeriod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_left_comm, ← h_term S]
  -- The period along `TwoGridPath.last` is `diagonalPeriodForm` at `(m, m)` by definition.
  rfl

end LastPathPeriods

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.SpanningForms
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Denominators and sizes on the last path, and the auxiliary forms

Let `Ξ = New.Data.lastPathPeriod Ψ y` be the sum attached to the last path. Its denominators are
small at the primes that do not divide `Nm Q` and, for the trivial twist, its conjugates are small.
Going back through the turns to the first path, and reading the values of a form from its pairings
with delta forms, we get integrality and size for the chain of lifts from `Y₀` to `Y_m` on the
restrictions of short forms. Throughout, `ϑ` is an `m`-fold twist, `Q` is its finite set of places,
`ϑ.normQ` is `Nm Q`, and sizes are measured by the parameters `x = D.x` and `b = D.b`. The
modulus `𝔪 = gridModulus ϑ` of the twist is the product of the chosen places to the power
`D.natB` (the number `b` as a natural number), times `Q`. The other numbers of the data that occur
are the level `D.M`, the order `D.q₁` of the root of unity that generates `E` over
`K = ℚ(√-P.d)`, the prime `P.d`, the ranks `D.n j` and the parameter `D.r`; at most
`D.natB * D.r ^ 4` boxes occur in each diagram of a weight on the last path.

## Main definitions and results

* `New.Data.exists_mul_lastPathPeriod_mem_embValRing`, `New.Data.norm_lastPathPeriod_le`:
  denominators and conjugates of `Ξ`.
* `New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod`: the index of the level times the
  pairing with the chain of lifts of a restriction is a constant multiple of `Ξ` divided by the
  constants of the turns.
* `New.Data.exists_dualPairing_eq_mul_lastPathPeriod`: the values of the chain of lifts, read by
  delta forms, with one constant for all twists, points and forms.
* `New.Data.exists_span_short_lifts_eq_top`: the space of forms on `Y₀` is spanned by forms with two
  properties: for every twist their scaled lifts are integral at the primes not dividing `Nm Q`, and
  for the trivial twist the conjugates of their lifts are small. The passage to target forms is
  `New.Data.exists_span_isAuxiliaryForm_eq_top`, in `New.Determinant.Twist.LongForms`.

Notions from other files:
* `New.Data.lastPathPeriod Ψ y`: the sum over the tuples of matrices `S` of `Ψ S` times the pairing
  of the lifts of the two forms `y` along the halves of the last path, integrated over the finite
  points of `Y^m_m`.
* `New.Data.gridLevelForms m`: the forms of level `J(𝔟)` on `Ỹ^m_0`, where the half `true` of the
  last path starts; `𝔟` is generated by `New.Data.gridLevelGen`.
* `New.Data.levelY ϑ m`: the level `J(𝔪₀)` on `Y_m`, where `𝔪₀` is the product of the chosen places
  and `Q`.
* `New.weylGauge κ e g v`: the largest `p`-adic absolute value of a coordinate of `g⁻¹ v`.
* `New.weylNormSq v`: the squared norm of `v` for the integral Gram matrix of the Weyl module.
* `New.Data.lowerChain ϑ`: the chain of lifts, that is the composite of the `m` theta lifts from
  `Y₀` to `Y_m`, with values in algebraic forms. `New.Data.lowerChainAtLevel ϑ` is the same map with
  values in the forms of the last level and its character; `levelY ϑ m` fixes these forms.
-/

noncomputable section

namespace New.Data

open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Submodule _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Space _root_.GRHReadable.New.Rows _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

variable {P : Parameters} (D : Data P)

/-! ### Denominators on the last path -/

/-! ### Sizes on the last path -/

/-! ### Going back through the turns -/

/-- There are constants `c ϑ`, path data `Ψ ϑ` on the last path, a number `β` and a restriction map
`r` from `gridLevelForms` onto the forms on `Y₀` of principal level at the chosen places, such that
the index of the level `levelY ϑ m` times the pairing of `y'` with the chain of lifts of `r φ`
equals `β * Ξ / c ϑ`. Here `Ξ` is `lastPathPeriod` of `Ψ ϑ` at the pair `(y', φ)`, the sum over the
tuples `S` of matrices on the last path of `Ψ ϑ S` times the integral of the pairing of the lifts of
`y'` and `φ` along its two halves. `HasAbsUpToNormPower c f` says that `‖c ϑ‖²` is
`C * ϑ.normQ ^ k * (f ϑ) ^ 2`, with `C` and `k` independent of `ϑ` and `ϑ.normQ` the product of the
norms of the places in the set `Q` of `ϑ`, and `f` is the product over the `m ^ 2` turns of
`turnRatio i j`, a product of ratios of Hecke values at the twist `ϑ`. -/
lemma exists_integral_lowerChainUpTo_eq_lastPathPeriod_oai : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist, IsPathDatum (lastPathBound ϑ) (TwoGridPath.last D.m).edges (Ψ ϑ)) ∧
      ∃ (β : ℂ) (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          stdLevelIndex (D.levelY ϑ D.m) *
              ∫ x : New.G D.E (D.signsY D.m),
                y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            β * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y' φ.val) / c ϑ) := by
  -- Start from the data of the first path and carry them through the turns to the last path; a
  -- multiple of the sum `lastPathPeriod` of the resulting data is then the period of the first
  -- path.
  obtain ⟨Ψ₀, hΨ₀, g, α, r, hr_onto, h_first⟩ := D.exists_isPathDatum_first
  obtain ⟨c, hc, h_turns⟩ := D.exists_transfersPeriods_first_last
  obtain ⟨Ψ, hΨ, h_back⟩ := h_turns _ Ψ₀ hΨ₀
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ∀ x : D.PeriodTriple, gridPeriod (.first D.m) Ψ₀ g x =
      β * ((lastPathPeriod (Ψ x.1) fun z ↦ z.rec x.2.1 x.2.2) / triangleGLCard false x.1 D.m / c
        x.1) :=
    h_back _ (D.isProportional_lastPathPeriod Ψ) g
  rw [prod_product' (range D.m) (range D.m) D.turnRatio] at hc
  refine ⟨c, hc, Ψ, hΨ, α * β, r, hr_onto, fun ϑ y' φ ↦ ?_⟩
  have h_index : triangleGLCard false ϑ D.m = stdLevelIndex (D.levelY ϑ D.m) :=
    LevelPlaces.card_GL_levelModulus (D.Y D.m) (D.levelPlaces ϑ)
  rw [h_first, hβ, ← h_index]
  field [show (triangleGLCard false ϑ D.m : ℂ) ≠ 0 from Nat.cast_ne_zero.2 Fintype.card_ne_zero]

/-! ### Values of a form from its pairings -/

/-! ### Integrality and size of the values -/

end New.Data

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod_oai := @GRHReadable.New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod_oai
