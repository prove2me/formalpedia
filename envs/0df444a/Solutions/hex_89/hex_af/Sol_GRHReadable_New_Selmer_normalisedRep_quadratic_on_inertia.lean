-- Prove2me | solution 1 for GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:16:37.282534+00:00
-- url     : https://prove2.me/submissions/56195213-e445-4df7-9c8b-e9989d9bc10f

import Mathlib
import Definitions.hex_9c.hex_ba.Def_GRHReadableT188
import Theorems.hex_17.hex_85.Thm_GRHReadable_New_GaloisRep_Attached_isLabelledAt
import Theorems.hex_0d.hex_6f.Thm_GRHReadable_New_Hall_classInner_evalGL
import Theorems.hex_87.hex_c4.Thm_GRHReadable_New_IsChar_isClassFunction
import Theorems.hex_0b.hex_ac.Thm_GRHReadable_New_IsChar_mem_virtualChars
import Theorems.hex_25.hex_48.Thm_GRHReadable_New_IsLabel_isIrreducibleChar_labelChar
import Theorems.hex_ff.hex_51.Thm_GRHReadable_New_Lift_mul
import Theorems.hex_4a.hex_bd.Thm_GRHReadable_New_Lift_rankPart_of_hasCommonLift
import Theorems.hex_38.hex_bb.Thm_GRHReadable_New_evalGL_labelChar_mul_det
import Theorems.hex_f7.hex_1f.Thm_GRHReadable_New_lift_detChar
import Theorems.hex_75.hex_ed.Thm_GRHReadable_New_rankPart_labelChar

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

namespace New

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Set _root_.Set _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

include hs hn hy

/-- Let `s` lie in the inertia group of `A` (`hs`), `n` be a unit of `A` (`hn`) and `y ^ n = π`
with `π` in `kˣ` (`hy`). Then `s ^ i • y / y = (s • y / y) ^ i` for every natural number `i`. -/
lemma inertia_pow_smul_div [SMulCommClass Γ k Ω] (i : ℕ) : s ^ i • y / y = (s • y / y) ^ i := by
  induction i with
  | zero => simp [ne_zero_of_tame_root hn hy]
  | succ i ih =>
    -- `s ^ i • y` is another `n`-th root of `π`, so `s` multiplies it by `s • y / y`.
    have root : (s ^ i • y) ^ n = algebraMap k Ω π := by simp [← smul_pow', hy]
    rw [pow_succ', mul_smul, smul_root_eq_ratio_mul hs hn hy root, mul_div_assoc, ih, pow_succ']

end Cohomology

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-! ### The tame theorem -/

end New

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.IsProGalois end GRHReadable.New.IsProGalois
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local and global Artin maps, algebraic Hecke characters and tame inertia

The file defines the local Artin map `New.artinAt` with values in `Γ^ab`, the global Artin map
`New.artinMap` of a number field `K`, and algebraic Hecke characters. In the parts on number fields,
`Γ` is the Galois group (`IsProGalois Γ K Ω`) of an algebraically closed field `Ω` over `K`; `Ω` has
no binder here (it is fixed elsewhere), and `New.ClosurePlace` is the type of valuation subrings of
`Ω`. For a local field, the file shows that the local Artin map sends uniformisers to inverse
Frobenii. At a place of a number field, it proves the main properties of the local Artin map
`New.localArtin`: the defining formula, compatibility with norms, its image, its relation to
`New.artinAt`, and tame inertia.

## Main definitions and results

* `New.artinAt`: the local Artin map at `v`, with values in the topological abelianisation of `Γ`.
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the abelianised Galois
  group. It is chosen (`Classical.epsilon`) so that each character of `Γ` takes on it the product of
  its values on the local Artin maps. This file does not prove that such a map exists;
  `New.abelianLift_artinMap_eq_finprod_of_exists` gives the product formula when one does.
* `New.algHeckeChars`, `New.AlgHeckeChar`: algebraic Hecke characters, as characters of the finite
  ideles (`New.AlgHeckeChar.character`) together with their infinity type
  (`New.AlgHeckeChar.infinityType`).
* `New.IsPlaceOver.isLocalArtin_localArtin`: the formula holds; the local theory in `ℚ̄_p` then
  applies.
* `New.IsTameGenerator`, `New.IsPlaceOver.exists_eq_pow_and_apply_conj_eq_pow`: tame generators of
  inertia, and the values on inertia of a homomorphism of exponent prime to `w`.
* `New.IsPlaceOver.tameGenerator`, `New.IsPlaceOver.tame_inertia`,
  `New.IsPlaceOver.exists_isTameUnit`: a chosen tame generator, and a unit of `K_w`
  whose symbol it is and whose residue generates the units of the residue field.

Notions from other files:
* `New.localArtin Γ A w`: a chosen homomorphism from `K_w^×` to the topological abelianisation of
  the decomposition group of `A`, pinned down on `K^×` by `New.IsLocalArtin`.
* `New.IsCompletionEmb w p Γ A j`: embeddings of `K_w` and of `Ω` (by `j`) in `ℚ̄_p` that induce `A`
  and make the decomposition group of `A` the Galois group of `ℚ̄_p` over `K_w`.
* `New.IsLocalArtin`: The homomorphism `f : Lˣ → Γ^ab` satisfies `New.Cohomology.classOfInvariant (χ
  (f x)) = −(δχ ∪ x)` for all continuous characters `χ` and all `x` in `Lˣ`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring `A` of `Ω` lies over the prime `w` of `K`: an integer of
  `K` is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.

## Relation to the literature

Known result: Local class field theory, with Brauer invariant, Artin map, norms and tame symbol. It
is proved for henselian fields such as fixed fields of decomposition groups, with the norm index in
prime degree coming from Tate's lemma on the Herbrand quotient. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Places.LocalFields`.
-/

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `New.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `New.IsLocalArtin`: writing `Art` for `New.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`New.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`New.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

namespace New

open _root_.Filter _root_.WithZero _root_.Units _root_.Module _root_.LinearMap _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.DFunLike _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.IsProGalois _root_.Valued
open scoped _root_.Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

namespace IsPlaceOver

open _root_.GRHReadable.Valuation _root_.Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w) [IsGalois K Ω]

include h

/-- For every `n` that is a unit at `A`, the tame generator multiplies some `n`-th root `y` of a
uniformiser `π` of `K` at `A` by a primitive `n`-th root of unity. -/
lemma exists_isPrimitiveRoot_tameGenerator_smul_div {n : ℕ} (hn : A.valuation n = 1) :
    ∃ (π : Kˣ) (y : Ω), IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧
      IsPrimitiveRoot (h.tameGenerator • y / y) n :=
  h.exists_tameGenerator.choose_spec n hn

end IsPlaceOver

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

/-- Let K be algebraically closed of characteristic 0 and φ: K[X] → A a ring homomorphism with
φ(X)^n = 1 for some n > 0. If φ(Q) = 0, then φ(P) = 0 for every P vanishing at all roots of
Q. -/
lemma map_eq_zero_of_roots {K A : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring A]
    (φ : K[X] →+* A) {P Q : K[X]} (h_unity : ∃ n > (0 : ℕ), φ X ^ n = 1) (hQ : φ Q = 0)
    (h_roots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 := by
  obtain ⟨n, hn, hX⟩ := h_unity
  -- The kernel of `φ` is generated by a divisor `G` of `X ^ n - 1`, which has simple roots.
  let G : K[X] := generator (RingHom.ker φ)
  have ker_iff (f : K[X]) : φ f = 0 ↔ G ∣ f := mem_iff_generator_dvd (RingHom.ker φ)
  have h_sep : G.Separable :=
    (X_pow_sub_one_separable_iff.mpr (mod_cast hn.ne')).of_dvd ((ker_iff _).mp (by simp [hX]))
  -- The roots of `G` are roots of `Q`, so of `P`; being simple, they give `G ∣ P`.
  rw [ker_iff] at hQ ⊢
  by_cases hP : P = 0
  · simp [hP]
  rw [IsAlgClosed.dvd_iff_roots_le_roots h_sep.ne_zero hP,
    Multiset.le_iff_subset (nodup_roots h_sep)]
  exact fun y hy ↦ (mem_roots hP).mpr (h_roots y ((isRoot_of_mem_roots hy).dvd hQ))

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Groups.CharacterTheory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The complex conjugate of a character is a character, that of the dual representation. -/
lemma IsChar.star (hχ : IsChar χ) : IsChar fun g : G ↦ conj (χ g) := by
  simp only [← hχ.apply_inv]
  obtain ⟨V, rfl⟩ := hχ
  exact ⟨.of (.dual V.ρ), funext fun g ↦ by simp⟩

omit [Finite G] in
/-- The pull-back along a homomorphism from a finite group of an `S`-linear combination of
characters is an `S`-linear combination of characters. -/
lemma comp_mem_virtualChars (hf : f ∈ virtualChars S G) {H : Type*} [Group H] [Finite H]
    (p : H →* G) : f ∘ p ∈ virtualChars S H :=
  -- precomposition with `p` is linear and maps characters to characters
  mapsTo_span (f := funLeft S ℂ p) (fun _ hχ ↦ hχ.comp p) hf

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

/-- An element `e` of the group algebra of a finite group `H` acts in the representation `σ` as
the sum of the operators `σ s` weighted by the coefficients of `e`. -/
lemma asAlgebraHom_eq_sum [Fintype H] : σ.asAlgebraHom e = ∑ s : H, e.coeff s • σ s := by
  simp [asAlgebraHom_def, MonoidAlgebra.lift_apply, sum_fintype]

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

/-- Let `i : G →* H` be a group homomorphism with `G` finite, `χ` a character of `H` and `s ∈ H`.
If the product of `χ ∘ i` with the character of a finite-dimensional representation `ρ` of `G` has
average zero, then `∑ g, χ (i g * s) • g` acts as zero in `ρ`. -/
lemma IsChar.asAlgebraHom_groupAlgElem_eq_zero {χ : H → ℂ} (hχ : IsChar χ) (i : G →* H) (s : H)
    (h_mean : finMean (χ ∘ i * ρ.character) = 0) :
    ρ.asAlgebraHom (groupAlgElem fun x : G ↦ χ (i x * s)) = 0 := by
  -- Let `τ` have character `χ`. The averaging projection of `(τ ∘ i) ⊗ ρ` has trace `0` by
  -- `h_mean`, so it vanishes.
  obtain ⟨τ, rfl⟩ := hχ
  have h_trace : trace ℂ (TensorProduct ℂ τ V) (tprod (τ.ρ.comp i) ρ).averageMap = 0 := by
    simpa [GroupAlgebra.average, trace_tensorProduct', FDRep.character, character, finMean,
      finsum_eq_sum_of_fintype] using h_mean
  have h_avg : (tprod (τ.ρ.comp i) ρ).averageMap = 0 :=
    (isProj_averageMap _).isIdempotentElem.eq_zero_of_trace_eq_zero h_trace
  -- Read this in `End τ ⊗ End V`, then apply `T : A ⊗ B ↦ trace (A * τ s) • B`.
  have h_tensor : ∑ u : G, τ.ρ (i u) ⊗ₜ[ℂ] ρ u = 0 := by
    apply (homTensorHomEquiv ℂ τ V τ V).injective
    simpa [GroupAlgebra.average] using h_avg
  let T : TensorProduct ℂ (τ →ₗ[ℂ] τ) (V →ₗ[ℂ] V) →ₗ[ℂ] V →ₗ[ℂ] V :=
    TensorProduct.lift (lsmul ℂ (V →ₗ[ℂ] V) ∘ₗ trace ℂ τ ∘ₗ mulRight ℂ (τ.ρ s))
  calc ρ.asAlgebraHom (groupAlgElem fun x : G ↦ τ.character (i x * s))
      = T (∑ u : G, τ.ρ (i u) ⊗ₜ[ℂ] ρ u) := by simp [T, FDRep.character, asAlgebraHom_eq_sum]
    _ = 0 := by rw [h_tensor, map_zero]

/-- For a character `χ` and finite-dimensional `ρ`, the element `∑ g, conj (χ g) • g` acts as zero
in `ρ` iff `χ` is orthogonal to the character of `ρ` for the inner product `New.classInner`. -/
lemma IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff (h : IsChar χ) :
    ρ.asAlgebraHom (groupAlgElem (conj ∘ χ)) = 0 ↔ classInner χ ρ.character = 0 := by
  refine ⟨fun h_zero ↦ ?_, fun h_zero ↦ ?_⟩
  · simpa [classInner, finMean, finsum_eq_sum_of_fintype, character, asAlgebraHom_eq_sum]
      using congrArg (trace ℂ V) h_zero
  · -- `IsChar.asAlgebraHom_groupAlgElem_eq_zero` for the character `conj χ`, with `i` the identity
    -- and `s = 1`
    simpa [asAlgebraHom_eq_sum] using h.star.asAlgebraHom_groupAlgElem_eq_zero (i := .id G) (s := 1)
      h_zero

end IrreducibleCharacters

end New

/-! ## Integrality of central projections -/

/-! ## Central projections as orthogonal projections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.HallAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescendsTo.iff_comp_inl_eq_evalGL _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalGL_detChar _root_.GRHReadable.New.labelChar_eq_greenTau _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.New.StableSubspace end GRHReadable.New.StableSubspace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hall algebra of class functions: induction product, Mackey formula, Frobenius reciprocity

`New.Hall k` is the space of complex-valued functions on similarity classes of square matrices of
all sizes over a field `k`. For finite `k` it is a commutative ℂ-algebra in which the constant
function `New.Hall.constOne` is invertible. From here on `k` is finite. Let δ denote the block
average `New.Hall.blockAverage` over block triangular matrices. Then δ is multiplicative (Mackey's
formula) and adjoint to the induction product. This yields the adjoint `New.Hall.skew` of
multiplication, a derivation for cuspidal functions, and Frobenius reciprocity along parabolic
subgroups.

## Main definitions and results

* `New.Hall k`: complex-valued functions on `New.SimClass k`. The product is
  `(f * h) g = ∑ W, f (g | W) * h (g | V / W)` over stable `W` (a `finsum`), and `1` is the
  indicator of size `0`. The constant function with value `1` is `New.Hall.constOne`.
* `New.Hall.blockAverage`, `New.Hall.IsCuspidal`: the average over block triangular maps;
  cuspidality.
* `New.Hall.blockAverage_mul`: Mackey's formula, `δ(F * H) = δF * δH`, by a bijection between the
  stable subspaces of the block maps and triples (pair of stable subspaces, map, shear).
* `New.Hall.rankInner_mul_eq_rankInner_skew`: for `f` supported in dimension `d`,
  `New.Hall.skew d f` is adjoint to multiplication by `f`.
* `New.Hall.skew_mul`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d c` is a derivation. It follows
  from Mackey's formula `New.Hall.blockAverage_mul` and the degree-zero case
  `New.Hall.rankInner_mul_of_isCuspidal`.
* `New.classInner_evalGL_prod`: the inner product `New.classInner` of a product with a class
  function `Y` is a mean over the group `New.parabolic b` of matrices that are block upper
  triangular for the levels `b : n → ι`; `New.blockHom b a` is the diagonal block of level `a`.

Notions from other files:
* `New.finMean`: the average of a complex function `f` on a finite set `G`: the sum of its values
  divided by the cardinality of `G`.
* `New.classInner f h`: the average over a finite group of `conj (f g) * h g`.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` and `Lib.LocalGL.Green.CuspidalFunctions` for sources.
-/

noncomputable section

namespace New.Hall

/-!
## Block averages, cuspidality and inner products

* `New.Hall.rankInner`, `New.Hall.skew`: the inner product in rank `n`, and the inner product of `F`
  with the block average of `H` in the second class.
* `New.Hall.brauerLift`, `New.Hall.mulMoebius`, `New.Hall.greenCuspidal`: the sum `β_η` of `η` over
  the eigenvalues, and the function `(β_η · μ) * constOne`, where μ = `New.Hall.moebius` is the
  inverse of `New.Hall.constOne`.
-/

/-! ## Mackey's formula for block averages -/

section MackeyFormula

open _root_.Module _root_.Submodule.Quotient _root_.GRHReadable.New.StableSubspace _root_.Module.Free _root_.LinearMap _root_.Fintype _root_.QuotientAddGroup

variable {k V W : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  (F H : Hall k) (a : End k V) (b : End k W)

/-- The block average of `F` at the classes of `a` and `b` is the average of `F` over the block maps
`New.blockTriangularEnd a b x`, the map `(w, v) ↦ (b w, x w + a v)` of `W × V` for `x : W →ₗ[k] V`,
for these representatives `a`, `b` rather than the chosen ones. -/
lemma blockAverage_simClassOf :
    F.blockAverage (simClassOf a) (simClassOf b) =
      finMean fun x : W →ₗ[k] V ↦ F (simClassOf (blockTriangularEnd a b x)) := by
  -- `blockAverage` is defined with the chosen representatives of the two classes; the isomorphisms
  -- `e` and `f` carry them to `a` and `b`, and `f × e` conjugates the block maps.
  obtain ⟨e, he⟩ : ∃ e : (Fin (simClassOf a).out.1 → k) ≃ₗ[k] V,
      ∀ x, e ((simClassOf a).out.2 x) = a (e x) := exists_equiv_simClassOf_out a
  obtain ⟨f, hf⟩ : ∃ f : (Fin (simClassOf b).out.1 → k) ≃ₗ[k] W,
      ∀ x, f ((simClassOf b).out.2 x) = b (f x) := exists_equiv_simClassOf_out b
  refine finMean_equiv (f.arrowCongr e).symm.toEquiv fun x ↦ congrArg F ?_
  exact simClassOf_eq_of_equiv (f.prodCongr e) (by simp [he, hf])

end MackeyFormula

/-!
## Block averages as adjoint of the induction product

* `New.Hall.rankInner_eq_classInner_simClassOf`, `New.Hall.classInner_evalGL`: inner products over
  the automorphisms of any `V`, or over `GL ι k`, depend only on the dimension.
-/

section InductionMean

open _root_.Module _root_.Pointwise _root_.LinearMap _root_.LinearMap.GeneralLinearGroup _root_.GRHReadable.New.StableSubspace _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.MulAction

attribute [local instance low] Fintype.ofFinite

variable {k V ι : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  {F H : Hall k} {a : End k V} (n : ℕ) (X A B : Hall k) [Fintype ι]

/-- The pairing `New.Hall.rankInner` in rank `dim V` is the mean over the automorphisms of `V`. -/
lemma rankInner_eq_classInner_simClassOf :
    rankInner (finrank k V) F H =
      classInner (fun g : (End k V)ˣ ↦ F (simClassOf g.val)) fun g : (End k V)ˣ ↦
        H (simClassOf g.val) := by
  -- Conjugate by the coordinates of a basis of `V`; this is how `simClassOf` is defined.
  refine finMean_equiv (congrLinearEquiv (finBasis k V).equivFun).1 fun g ↦ ?_
  congr!
  all_goals exact (Quot.sound ⟨_, rfl⟩).symm

/-- `Hall k` is the space of complex functions on similarity classes of matrices over the finite
field k, with product given by parabolic induction. In it, `rankInner n (A * B) X`, the
GL_n(k)-average of conj(A * B)·X, equals ∑_{p+q=n} `rankInner p A (skew q B X)`. Here `skew q B X`
sends a class a to the GL_q(k)-average over b of conj B(b) times the block average of X at (a,
b). -/
lemma rankInner_mul_eq_sum_skew :
    rankInner n (A * B) X =
      ∑ p ∈ HasAntidiagonal.antidiagonal n, rankInner p.1 A (skew p.2 B X) := by
  -- Expand `A * B` as a sum over pairs `(g, U)`, `U` a `g`-stable subspace, and sum first over `g`
  -- in the stabiliser of `U`, which is the group of block triangular matrices for `U ⊕ Z`.
  let d (U : Submodule k (Fin n → k)) : ℕ := finrank k U
  have smul_eq (g : (End k (Fin n → k))ˣ) {U Y : Submodule k (Fin n → k)} (h : ∀ x ∈ U, g.1 x ∈ Y)
      (hd : d Y = d U) : g • U = Y :=
    eq_of_le_of_finrank_eq (map_le_iff_le_comap.2 h)
      (((toLinearEquiv g).finrank_map_eq U).trans hd.symm)
  -- A sum over dimensions `p ≤ n` is a sum over subspaces, each weighted by `1 / #{dim = p}`.
  have image_d : Finset.range (n + 1) = univ.image d := by
    refine Subset.antisymm (fun p hp ↦ ?_) (by simp [subset_iff, (finrank_le _).trans, d])
    obtain ⟨f, hf⟩ : ∃ f : (Fin p → k) →ₗ[k] Fin n → k, Function.Injective f :=
      finrank_le_iff_exists_linearMap.1 (by simpa [Nat.lt_succ_iff] using hp)
    exact mem_image.2 ⟨_, mem_univ _, (finrank_range_of_inj hf).trans (finrank_fin_fun k)⟩
  have sum_dim (M : ℕ → ℂ) : ∑ p ∈ .range (n + 1), M p = ∑ U, M (d U) / #{Y | d Y = d U} := by
    rw [sum_comp (fun p ↦ M p / (#{Y | d Y = p} : ℂ)) d]
    exact sum_congr image_d (by simp [field])
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, rankInner, finMean_eq, sum_dim]
  -- Expanding the product, the left side is a sum over the pairs `(g, U)`.
  suffices h_pairs : (∑ x : Σ g : (End k (Fin n → k))ˣ, StableSubspace g.1,
        starRingEnd ℂ (A (simClassOf x.2.endOnSub)) * starRingEnd ℂ (B (simClassOf x.2.endOnQuot)) *
          X (simClassOf x.1.1)) / (Fintype.card (End k (Fin n → k))ˣ : ℂ) =
      ∑ U, rankInner (d U) A (skew (n - d U) B X) / (#{Y | d Y = d U} : ℂ) by
    simpa [mul_simClassOf, sum_mul, sum_sigma', finsum_eq_sum_of_fintype] using h_pairs
  -- Reindex the pairs `(g, U)` by `U` first, then `g` in its stabiliser.
  let pairs : (Σ U : Submodule k (Fin n → k), stabilizer (End k (Fin n → k))ˣ U) ≃
      Σ g : (End k (Fin n → k))ˣ, StableSubspace g.1 :=
    { toFun x := ⟨x.snd, x.fst, map_le_iff_le_comap.1 x.snd.property.le⟩
      invFun y := ⟨y.snd.val, y.fst, smul_eq y.fst y.snd.property rfl⟩ }
  rw [← pairs.sum_comp, Fintype.sum_sigma, sum_div]
  congr with U
  -- The orbit of `U` consists of the subspaces of the same dimension.
  have mem_orbit (Y : Submodule k (Fin n → k)) : d Y = d U ↔ Y ∈ orbit (End k (Fin n → k))ˣ U := by
    refine ⟨fun hY ↦ ?_, ?_⟩
    · obtain ⟨g, hg⟩ := exists_linearEquiv_restrict_eq (.ofFinrankEq U Y hY.symm)
      exact ⟨ofLinearEquiv g, smul_eq _ (fun x hx ↦ by simp [← hg ⟨x, hx⟩]) hY⟩
    · rintro ⟨g, rfl⟩
      exact (toLinearEquiv g).finrank_map_eq U
  -- The stabiliser of `U` is parametrised by the three blocks.
  obtain ⟨Z, hZ⟩ : ∃ Z, IsCompl U Z := U.exists_isCompl
  let e : (Z × U) ≃ₗ[k] Fin n → k := Z.prodEquivOfIsCompl U hZ.symm
  -- The automorphism of `Z × U` with diagonal blocks `b`, `a` and off-diagonal block `x`, carried
  -- to `Fin n → k` by `e`, maps `U` into `U`; an element of the stabiliser maps `U` onto `U`.
  have skewProd_mem (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) (u : U) :
      (congrLinearEquiv e (ofLinearEquiv (.skewProd (toLinearEquiv b) (toLinearEquiv a) x)) :
        End k (Fin n → k)) u ∈ U := by
    simp [e]
  have map_eq (g : (End k (Fin n → k))ˣ) (hg : g ∈ stabilizer (End k (Fin n → k))ˣ U) :
      U.map (toLinearEquiv g : (Fin n → k) →ₗ[k] Fin n → k) = U := hg
  let blocks : (End k U)ˣ × (End k Z)ˣ × (Z →ₗ[k] U) ≃ stabilizer (End k (Fin n → k))ˣ U :=
    { toFun := fun (a, b, x) ↦
        ⟨congrLinearEquiv e (ofLinearEquiv (.skewProd (toLinearEquiv b) (toLinearEquiv a) x)),
          smul_eq _ (fun u hu ↦ skewProd_mem a b x ⟨u, hu⟩) rfl⟩
      invFun := fun ⟨g, hg⟩ ↦
        (ofLinearEquiv ((toLinearEquiv g).ofSubmodules U U (map_eq g hg)),
          congrLinearEquiv (U.quotientEquivOfIsCompl Z hZ)
            (ofLinearEquiv (Quotient.equiv U U (toLinearEquiv g) (map_eq g hg))),
          U.projectionOnto Z hZ ∘ₗ domRestrict g Z)
      left_inv := by aesop_cat
      right_inv _ := by
        ext : 2
        simp [e, LinearMap.ext_iff]
        grind [projection_add_projection_eq_self] }
  -- Orbit-stabiliser: the order of the group is `#{dim = d U}` times that of the stabiliser, so
  -- the term of `U` is the weight times an average over the stabiliser.
  rw [← card_orbit_mul_card_stabilizer_eq_card_group _ U,
    Fintype.card_of_subtype {Y | d Y = d U} fun Y ↦ (mem_filter_univ Y).trans (mem_orbit Y),
    Nat.cast_mul, div_mul_eq_div_div_swap, ← finMean_eq, finMean_equiv blocks fun _ ↦ rfl]
  -- For the element with blocks `a`, `b`, `x`, the restriction to `U` is `a`, the map on the
  -- quotient is similar to `b`, and the whole map to `blockTriangularEnd a b x`.
  have h_sub (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).2.endOnSub = simClassOf a.1 := by
    refine congrArg simClassOf (LinearMap.ext fun u ↦ Subtype.ext ?_)
    simp [pairs, blocks, ↓Equiv.coe_fn_mk, e, endOnSub]
  have h_quot (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).2.endOnQuot = simClassOf b.1 :=
    simClassOf_endOnQuot _ (by simp [pairs, blocks, ↓Equiv.coe_fn_mk, e]) _
      (projectionOnto_surjective hZ.symm) (by simp [pairs, ↓Equiv.coe_fn_mk])
  have h_whole (a : (End k U)ˣ) (b : (End k Z)ˣ) (x : Z →ₗ[k] U) :
      simClassOf (pairs ⟨U, blocks (a, b, x)⟩).1.1 = simClassOf (blockTriangularEnd a.1 b.1 x) :=
    simClassOf_eq_of_equiv e.symm (by simp [pairs, blocks, ↓Equiv.coe_fn_mk, e, add_comm])
  -- Both sides become means over `a`, `b`, `x`: `dim Z = n - dim U`, and `blockAverage_simClassOf`
  -- computes the block average on the representatives `a`, `b`.
  have dim_eq : n = finrank k Z + finrank k U := by simpa using e.finrank_eq.symm
  simp [h_sub, h_quot, h_whole, d, finMean_prod, rankInner_eq_classInner_simClassOf,
    blockAverage_simClassOf, skew, classInner, mul_assoc, ← finMean_const_mul, dim_eq]

end InductionMean

/-!
## Adjoint of multiplication by a class function

* `New.Hall.skew_of_isCuspidal`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d f c` is the scalar
  `New.Hall.rankInner d f c` times the unit.
-/

section SkewOperator

open _root_.Module _root_.GRHReadable.Finset _root_.Finset

variable {k : Type*} [Field k] [Finite k]
  {F H c f : Hall k} {d n : ℕ} {o : SimClass k} (hc : c.IsCuspidal) (hd : d ≠ 0)

/-- Here `rankInner m F₁ F₂` is the average over g ∈ GL_m(k) of conj F₁(g)·F₂(g), and `skew d f F`
sends a class a to the average over b ∈ GL_d(k) of conj f(b) times the block average
(`New.Hall.blockAverage`) of `F` at (a, b). Adjunction: if `f` vanishes on the classes of dimension
other than `d`, then `rankInner (d + n) (f * H) F = rankInner n H (skew d f F)`, where `*` is the
parabolic induction product. -/
lemma rankInner_mul_eq_rankInner_skew (hf : ∀ c : SimClass k, c.dim ≠ d → f c = 0) :
    rankInner (d + n) (f * H) F = rankInner n H (skew d f F) := by
  -- In the expansion `rankInner_mul_eq_sum_skew` over the sizes (p, q) of the two diagonal blocks
  -- only (p, q) = (n, d) survives, as `f` vanishes off dimension `d`.
  rw [mul_comm, rankInner_mul_eq_sum_skew, sum_eq_single_of_mem (n, d) (by simp [add_comm])]
  intro p hp hne
  have h_size : p.2 ≠ d := by grind [HasAntidiagonal.mem_antidiagonal]
  simp [hf, h_size, rankInner, skew]

omit [Finite k] in
/-- The only class of dimension `0` is that of the zero map of the zero space. -/
lemma eq_simClassOf_zero_of_dim_eq_zero (h_dim : o.dim = 0) :
    o = simClassOf (0 : End k (Fin 0 → k)) := by
  -- Both spaces are zero, so any isomorphism intertwines the maps.
  rw [← simClassOf_out o]
  exact simClassOf_eq_of_equiv (.funCongrLeft k k (finCongr h_dim.symm)) (by subsingleton)

end SkewOperator

end New.Hall

/-!
## Frobenius reciprocity along parabolic subgroups

The proof removes the largest level and uses the adjunction
`New.Hall.rankInner_mul_eq_rankInner_skew`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Hall _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv

variable {k m n ι : Type*} [Field k] [Fintype m] [Fintype n] [DecidableEq n]
  [LinearOrder ι] (b : n → ι) (F : ι → Hall k)

/-- Reindexing the rows and columns of a matrix by one bijection does not change its similarity
class. -/
lemma simClassOf_submatrix [DecidableEq m] (e : m ≃ n) (M : Matrix n n k) :
    simClassOf (M.submatrix e e).toLin' = simClassOf M.toLin' :=
  simClassOf_eq_of_equiv (.funCongrLeft k k e.symm) (by simp [funext_iff])

/-- A function on `GL n k` that is invariant under conjugation is the restriction of a function on
similarity classes. -/
lemma exists_eq_evalGL {Y : GL n k → ℂ} (h_conj : IsClassFunction Y) :
    ∃ X : Hall k, Y = Hall.evalGL X := by
  -- Matrices in the same similarity class are conjugate, by the matrix of the intertwiner `e`.
  refine (factorsThrough_iff Y).1 fun g l h_cls ↦ ?_
  obtain ⟨e, he⟩ := simClassOf_eq_iff.1 h_cls.symm
  have h_g : g = toLin.symm (.ofLinearEquiv e) * l * (toLin.symm (.ofLinearEquiv e))⁻¹ := by
    simp_all [← toLin.injective.eq_iff, eq_mul_inv_iff_mul_eq, Units.ext_iff, DFunLike.ext_iff]
  rw [h_g, h_conj l]

/-- **Frobenius reciprocity.** Let `k` be a finite field. Each `F a` is a complex function on
similarity classes of square matrices over `k` of all sizes, in `Hall k`, whose product is parabolic
induction. Let `s` contain all levels `b i` and let `Y` be a class function on `GL n k`. Restrict
each `F a`, `a ∈ s`, to classes of the size of the block of level `a`, and take the product. The
mean over `GL n k` of conj of this product times `Y` equals the mean over block upper triangular `g`
of `conj (∏ a ∈ s, F a (g_a)) * Y g`. Here `g_a` is the diagonal block of level `a`. -/
lemma classInner_evalGL_prod [Finite k] {s : Finset ι} (hs : ∀ i : n, b i ∈ s) (Y : GL n k → ℂ)
    (hY : IsClassFunction Y) :
    classInner (∏ a ∈ s, (F a).rankPart (Fintype.card {i // b i = a})).evalGL Y =
      classInner (∏ a ∈ s, (F a).evalGL ∘ blockHom b a) fun g : parabolic (R := k) b ↦ Y g.val := by
  obtain ⟨X, rfl⟩ := exists_eq_evalGL hY
  clear hY
  -- Induction on the set of levels, removing the largest level `m`.
  induction s using induction_on_max generalizing n X with
  | empty => simp_all [← isEmpty_iff, classInner, Hall.evalGL, eq_simClassOf_zero_of_dim_eq_zero]
  | insert m s hm ih => ?_
  -- With the indices of level `m` put first by `e`, the matrix `M g` of an element of `parabolic b`
  -- has a zero upper right block and invertible diagonal blocks.
  let e := sumCompl (b · = m)
  let M (g : parabolic (R := k) b) := g.1.1.submatrix e e
  have h_zero (g : parabolic (R := k) b) : (M g).toBlocks₁₂ = 0 :=
    ext fun _ _ ↦ g.2 (by grind [sumCompl_apply_inl, sumCompl_apply_inr])
  have h_blocks (g : parabolic (R := k) b) :
      fromBlocks (M g).toBlocks₁₁ 0 (M g).toBlocks₂₁ (M g).toBlocks₂₂ =
        g.val.val.submatrix e e := by
    rw [← h_zero g, fromBlocks_toBlocks]
  have h_unit (g : parabolic (R := k) b) : IsUnit (M g).toBlocks₁₁ ∧ IsUnit (M g).toBlocks₂₂ := by
    have h_M_unit :
        IsUnit (fromBlocks (M g).toBlocks₁₁ 0 (M g).toBlocks₂₁ (M g).toBlocks₂₂) := by
      rw [h_blocks g]
      simp
    exact isUnit_fromBlocks_zero₁₂.1 h_M_unit
  -- Move the factor of level `m` to the other side (`rankInner_mul_eq_rankInner_skew`) and apply
  -- the induction hypothesis to the indices of the other levels.
  let b' (i : {i // ¬b i = m}) := b i
  have h_card (a : ι) (ha : a ∈ s) : card {i // b i = a} = card {i // b' i = a} :=
    card_congr (subtypeSubtypeEquivSubtype (q := (b · = a)) (by grind)).symm
  have h_prod : ∏ a ∈ s, (F a).rankPart (card {i // b i = a}) =
      ∏ a ∈ s, (F a).rankPart (card {i // b' i = a}) :=
    prod_congr rfl fun a ha ↦ by rw [h_card a ha]
  have hs' (i : {i // ¬b i = m}) : b' i ∈ s := by grind
  have h_notMem : m ∉ s := by grind
  rw [classInner_evalGL, prod_insert h_notMem, ← card_congr e, card_sum,
    rankInner_mul_eq_rankInner_skew (by grind [rankPart]), ← classInner_evalGL, h_prod, ih b' hs']
  simp [skew, ← classInner_evalGL, classInner, blockAverage_simClassOf, ← finMean_const_mul,
    ← finMean_prod (Prod.rec _), Hall.evalGL]
  -- A matrix with invertible diagonal blocks and a zero upper right block is invertible, and it is
  -- block triangular for the levels `b` when its block of the levels in `s` is so for `b'`.
  have h_unit_inv (t : parabolic (R := k) b' × GL {i // b i = m} k ×
      (({i // b i = m} → k) →ₗ[k] {i // ¬b i = m} → k)) :
      IsUnit (reindex e e (fromBlocks t.2.1 0 t.2.2.toMatrix' t.1.1)) := by
    simp
  have h_tri_inv (t : parabolic (R := k) b' × GL {i // b i = m} k ×
      (({i // b i = m} → k) →ₗ[k] {i // ¬b i = m} → k)) :
      BlockTriangular (fromBlocks t.2.1 0 t.2.2.toMatrix' t.1.1) (b ∘ e) := by
    have h_tri : BlockTriangular t.1.1.1 b' := t.1.2
    simp [e, BlockTriangular]
    grind [BlockTriangular]
  -- The left side is now a mean over the two diagonal blocks and the lower left block, which
  -- parametrise `parabolic b`.
  let blocks : parabolic (R := k) b ≃ parabolic (R := k) b' ×
      GL {i // b i = m} k × (({i // b i = m} → k) →ₗ[k] {i // ¬b i = m} → k) :=
    { toFun g := (⟨(h_unit g).2.unit, g.2.submatrix⟩, (h_unit g).1.unit, (M g).toBlocks₂₁.toLin')
      invFun t := ⟨(h_unit_inv t).unit, blockTriangular_reindex_iff.2 (h_tri_inv t)⟩
      left_inv := by aesop_cat
      right_inv := by aesop_cat }
  apply finMean_equiv blocks
  simp_intro g [blocks, mul_left_comm, ← mul_assoc, h_notMem]
  symm
  congr!
  · -- The blocks of the levels in `s` agree up to a bijection of their index sets.
    exact (simClassOf_submatrix (subtypeSubtypeEquivSubtype (by grind)) _).symm
  -- The matrix `g` is similar to the block triangular matrix of its blocks.
  rw [← simClassOf_submatrix e, ← h_blocks, simClassOf_eq_iff]
  use LinearEquiv.sumArrowLequivProdArrow _ _ k k
  simp [fromBlocks_mulVec]
  -- both sides are the pair of the two parts of `x`
  exact fun x ↦ rfl

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Green.TauFunctions
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.faithfulChar_injective _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

This file studies Green's characters of `GL n k` over a finite field `k` that are attached to
squarefree polynomials. These characters live in `New.Hall k`, the complex-valued functions on
similarity classes of square matrices of all sizes, with parabolic induction as product. A faithful
character `T` of the algebraic closure `K` gives characters `θ_x = New.thetaChar T Q x`. For a label
`c`, they also give the product `Ξ_c = New.labelChar T c` of the `τ_P` over the irreducible factors
`P` of `c`. The file proves the symmetries of `θ_x`. It shows that the `τ_P` are cuspidal and
orthonormal and do not depend on the chosen root.

## Main definitions and results

* `New.faithfulChar`, `New.thetaChar`: a faithful character `T` of the algebraic closure, and the
  power `θ_x` of `T` attached to an element `x` of the subfield with `Q` elements.
* `New.greenTau`, `New.labelChar`: the function `τ_P` of an irreducible `P`, and the product `Ξ_c`
  of the `τ_P` over the irreducible factors of `c`.
* `New.IsLabel`: labels of degree `r`, which are monic squarefree polynomials with nonzero constant
  term.
* `New.charName`: for `T` faithful, the isomorphism χ ↦ x_χ from the multiplicative characters of
  the finite field k onto k^×; its inverse sends a unit a to the restriction of θ_a to k.
* `New.rankInner_greenTau`: the `τ_P` are orthonormal.
* `New.labelChar_degree_bounds`: let `q = |k|`. Let `c` be a label of degree `r`
  (`New.IsLabel r c`), with `r = card n`. Let `Ξ = New.labelChar T c` on `GL n k`. Then the real
  part of `Ξ(1)` is non-negative. Also `Ξ(1) conj Ξ(1) / |GL n k|` is at least
  `(1 - r / q) / q ^ r`.

Notions from other files:
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ (`moebius`) of 𝟙 (for any F, `F.mulMoebius` is the pointwise
  product F·μ), multiplied in the induction product by the constant function 𝟙.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.evalGL`: For a complex function F on similarity classes and an invertible matrix g in
  `GL n k`, indexed by a finite type n, the value of F at the class of the endomorphism of `n → k`
  given by g.
* `New.Hall.rankInner`: For n and complex functions F, H on similarity classes, the average over
  GL_n(k) of the conjugate of F times H.

## Relation to the literature

Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Only cuspidal
characters and their products over squarefree polynomials are treated, named through a fixed
character of the algebraic closure, with cuspidality, orthonormality, independence of the chosen
root and a degree bound. Hall polynomials are not covered. Source: J. A. Green, The characters of
the finite general linear groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all
matrices, Z. Chen, arXiv 2408.06191, Prop. 3.2.
-/

noncomputable section

namespace New

/-!
## Green's characters of squarefree polynomials and their idempotents

Choices are made with `Classical.epsilon`.
-/

/-!
## The characters θ_x and the name x_χ of a character of k^×

Fix a multiplicative character `T : K → ℂ`. For x with x^(Q−1) = 1, `thetaChar T Q x` is the
character θ_x = T^e, where T(x) = exp(2πi/(Q−1))^e.

* `New.thetaChar_apply_pow`: the key symmetry, θ_x(z^m) = (T^a)(x) when T(z) = exp(2πi/N)^a and
  N = (Q − 1)m ≠ 0. It gives `New.thetaChar_mul` (θ_{xy} = θ_x θ_y on (Q−1)-th roots of unity) and
  `New.thetaChar_eq_apply_norm_pow` (the change from Q to Q^r is composition with a norm).
-/

section ThetaCharacters

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  {Q Q' m : ℕ} {x y z : K}

open _root_.Complex _root_.MulChar _root_.GRHReadable.Finite _root_.Finite _root_.GRHReadable.Nat _root_.Nat _root_.Units

variable [IsFaithfulMulChar K T]

/-- The inverse of `charName T` sends a unit `a` to the restriction of θ_a to `k`. -/
private lemma charName_symm_apply (a : kˣ) (y : k) :
    (charName T).symm a y = thetaChar T (Nat.card k) (algebraMap k K a) (algebraMap k K y) :=
  rfl

/-- Let `T` be faithful (`K` algebraically closed, `T : K → ℂ` injective), and let θ_a = T^j
(j = `thetaExponent`) be formed with Q = |k|. Let x_χ = `charName T χ` ∈ kˣ be the element attached
to a multiplicative character χ of `k` by inverting the isomorphism a ↦ θ_a restricted to `k`. Then
θ_{x_χ}(y) = χ(y) for all y ∈ k, so every χ is the restriction of θ_{x_χ} to `k`. -/
lemma thetaChar_charName (χ : MulChar k ℂ) (y : k) :
    thetaChar T (Nat.card k) (algebraMap k K (charName T χ)) (algebraMap k K y) = χ y := by
  rw [← charName_symm_apply, MulEquiv.symm_apply_apply]

end ThetaCharacters

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Characters
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.GaloisRep.PadicPlaceEmbedding end GRHReadable.New.GaloisRep.PadicPlaceEmbedding
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsCrystalline end GRHReadable.New.Period.IsCrystalline
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic avatars of Hecke characters and local conditions for twists and characters

The file constructs the `p`-adic avatar of an algebraic Hecke character of a totally complex field
`K`. This is a continuous character of the absolute Galois group `Γ`, defined after fixing
`ι : ℂ ≃ ℚ̄_p`. The file then studies local conditions on a Galois representation `r` at a place `A`
of `Ω`: finite type, good, Hodge–Tate jumps, and polynomials killing an element.

## Main definitions and results

* `New.AlgHeckeChar.avatar`: the continuous character of `Γ` obtained from an algebraic Hecke
  character `(θ, n)` by correcting `ι ∘ θ` at the places above `p`. It is multiplicative in
  `(θ, n)`.
* `New.GaloisRep.localConditions_twist`: how the local conditions `New.GaloisRep.IsFiniteTypeAt`
  (finite type), `New.GaloisRep.IsGoodAt` (unramified, or crystalline above `ℓ`),
  `New.GaloisRep.JumpsRelAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills
  an element) behave when a representation is multiplied by a character. It collects the four
  lemmas `IsFiniteTypeAt.twist`, `IsGoodAt.twist`, `JumpsRelAt.twist` and `PolyKillsAt.twist`.
* `New.Period.isPotentiallyCrystalline_of_unramified_char`: take a continuous `p`-adic character `ν`
  of an open subgroup of `G_p`, trivial on inertia near `1`. An algebra on which `ν` acts by scalars
  is potentially crystalline (`IsPotentiallyCrystalline.of_unramified_char`) with the jumps of the
  trivial action (`jump_eq_jump_one_of_unramified_char`). Weil elements act on its Weil–Deligne
  representation through `ν` (`isKilledBy_X_sub_C_of_unramified_char`).
* `New.GaloisRep.localConditions_char_of_finite_image_inertia`: the conditions for a character with
  finite image on inertia, collected from `IsFiniteTypeAt.scalar_of_finite_image_inertia`,
  `hasJumpsAt_zero_of_finite_image_inertia` and `polyKillsAt_X_sub_C_of_finite_image_inertia`.
* `New.GaloisRep.AvatarCompatAt`: local-global compatibility for the ℓ-adic avatar
  `New.AlgHeckeChar.avatar` of an algebraic Hecke character θ of a totally complex field E;
  `New.GaloisRep.AvatarCompatAt.isSphericalAbove_of_unramified` is its consequence where θ is
  unramified.
* `New.GaloisRep.avatarCompatAt_of_type_eq_zero`: it holds at a place w of E if the infinity type
  vanishes at the embeddings over w.

Notions from other files:
* `New.AlgHeckeChar`: The type of algebraic Hecke characters of K: pairs (θ, n) of a character of
  the finite ideles and its infinity type, as in `New.algHeckeChars`.
* `New.Period.IsPotentiallyCrystalline`: the elements of `Bmax ⊗ T` fixed by all `g` near `1`
  (`New.Period.Dpcris`) span `Bmax ⊗ T` over `Bmax`.
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e`, each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)` and the embedding `γ` of `ℚ̄_ℓ` in `ℂ_ℓ` given by `g`, the Hodge–Tate jumps of
  `r` at `γ`, with multiplicity, are `J` at the embedding `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: `T` is potentially crystalline and the polynomial `P` kills
  `New.Period.linearFrob ρ s k`, the `Bmax`-linear extension of `φ ^ k s ⊗ ρ s` from `Dpcris`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known result: Characters with finite image on inertia are potentially crystalline of weight 0. Only
the potentially unramified case of the theorem on locally algebraic characters is covered, together
with the jumps and the action of Weil elements. The period is a solution of Lang's equation for GL_1
in A_inf with coefficients, and no Lubin–Tate theory is used. Source: B. Conrad, Lifting global
representations with local properties (preprint 2011), Appendix B; J.-P. Serre, Abelian l-adic
representations (1968), III, Appendix.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and
`Lib.PadicHodge.Crystalline.Regularity`.
-/

/-!
## p-adic avatars of algebraic Hecke characters

Let `K` be a totally complex number field with absolute Galois group `Γ`, and fix `ι : ℂ ≃ ℚ̄_p`. An
algebraic Hecke character (`New.AlgHeckeChar`) is a pair `(θ, n)`: a character of the finite ideles
with open kernel (`θ.character` in the code) and integers `n σ` (`θ.infinityType σ`), with
`θ x = ∏ σ, σ x ^ (-n σ)` on `Kˣ`. Correcting `ι ∘ θ` at the places above `p` gives a character that
is trivial on `Kˣ`, so it comes from `Γ` by `New.exists_comp_artinMap`.
-/

/-!
## Local conditions at a place and closure properties of killing polynomials

The local conditions on a representation `r` of `Gal(Ω/E)` at a place `A` of `Ω` used here are:
* `New.GaloisRep.IsFiniteTypeAt`: trivial on inertia near `1` away from `ℓ`, potentially
  crystalline above `ℓ`;
* `New.GaloisRep.IsGoodAt`: unramified away from `ℓ`, crystalline above `ℓ`;
* `New.GaloisRep.PolyKillsAt`: a polynomial kills `r s` away from `ℓ` and, above `ℓ`, kills
  `linearFrob` of each Weil pair `(s, k)`, its action on the Weil–Deligne representation.
-/

namespace New.GaloisRep

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.IsCrystalline _root_.GRHReadable.New.GaloisRep.PadicPlaceEmbedding

variable {ℓ : ℕ} {E m : Type} {A : ClosurePlace} [ThePrime ℓ] [Field E] [EmbeddedNumberField E]
  [Fintype m] [DecidableEq m] {r : GalRep ℓ E m}

/-- Let `A` be a place not above `ℓ`, let `r` be of finite type at `A` (trivial on inertia near
`1`), and let `s` be an inertia element killed by `P`, that is, `P (r s) = 0`. Then `Q (r s) = 0`
for every polynomial `Q` that vanishes at all roots of `P`. -/
lemma IsFiniteTypeAt.aeval_eq_zero_of_roots (hr : IsFiniteTypeAt r A) (hA : A.valuation ℓ = 1)
    {s : Gal(Ω/E)} (hs : s ∈ inertiaGroup Gal(Ω/E) A) {P : (PadicAlgCl ℓ)[X]}
    (hP : PolyKillsAt r A s P) (Q : (PadicAlgCl ℓ)[X])
    (h_roots : ∀ x : PadicAlgCl ℓ, P.IsRoot x → Q.IsRoot x) : aeval (r s).val Q = 0 := by
  -- Powers of `s` come arbitrarily close to `1` and stay in inertia, so `r s` has finite order.
  obtain ⟨n, hn, h_one⟩ : ∃ n ≥ 1, s ^ n ∈ inertiaGroup Gal(Ω/E) A → r (s ^ n) = 1 :=
    ((mapClusterPt_one_atTop_pow s).frequently (hr.1 hA)).forall_exists_of_atTop 1
  -- Hence a polynomial kills `r s` as soon as it vanishes at the roots of one that does.
  refine map_eq_zero_of_roots _ ⟨n, hn, ?_⟩ (hP.1 hA) h_roots
  simpa [Units.ext_iff] using h_one (pow_mem hs n)

end New.GaloisRep

/-! ## Local conditions of the twist of a representation by a character -/

/-!
## Potential crystallinity of p-adic characters unramified near 1

Let `Γ` be a topological group and `toGp`, from the instance `𝒥 : OverGp Γ p`, the given
homomorphism from `Γ` to `G_p`. If `toGp` is an open embedding, a continuous `p`-adic character `ν`
of `Γ` that is trivial on inertia near `1` is potentially crystalline. The monoid
`New.Period.FrobGal = ℕ × G_p` acts on `New.Period.Ainf`, the pair `(k, s)` as `φ ^ k s`.
`New.Period.IsWeilPair s k` says that `s` acts on the residue field as `x ↦ x ^ (1 / p ^ k)`.

* `New.Period.exists_unramified_period`: a case of Lang's theorem, a unit `y` of `A_inf ⊗ T`, for a
  finite free `ℤ_p`-algebra `T` and `a ∈ T`, with `φ ^ k s y = y` and `s y = a ^ k y` for every Weil
  pair `(s, k)`, when `1 - a` is nilpotent modulo `p`.
-/

/-!
## Local conditions for characters and for avatars with vanishing type

The local conditions `New.GaloisRep.IsFiniteTypeAt`, `New.GaloisRep.IsGoodAt`,
`New.GaloisRep.HasJumpsAt` and `New.GaloisRep.PolyKillsAt` for characters, at a valuation subring A
of Ω over a place w of E.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Avatar.HeckeBaseChange
attribute [-instance] _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.CosetDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

omit [Finite k₀] in
/-- Renumbering the rows and columns along `e` keeps the relation `DescendsTo` with `X`. -/
lemma descendsTo_comp_reindexGL {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    {Ψ : GalSemidirect k k' n' → ℂ} {X : Hall k₀} (hΨ : DescendsTo Ψ X) :
    DescendsTo
    (Ψ ∘ SemidirectProduct.map (reindexGL e).toMonoidHom (MonoidHom.id Gal(k'/k))
      (reindexGL_comp_galActionGL e))
      X := by
  intro σ hσ s γ hs hγ
  set ρ : GalSemidirect k k' n →* GalSemidirect k k' n' :=
    map (reindexGL e).toMonoidHom (.id _) (reindexGL_comp_galActionGL e)
  -- `ρ s` is a root of the renumbered `γ`, which is similar to `γ`.
  have h_pow : ρ s ^ orderOf σ = inl ((reindexGL e γ).map (algebraMap k₀ k')) := by
    rw [← map_pow, hγ]
    -- `ρ` renumbers the matrix part, which commutes with applying `algebraMap k₀ k'` to the entries
    rfl
  calc Ψ (ρ s) = X.evalGL (reindexGL e γ) := hΨ σ hσ (ρ s) (reindexGL e γ) hs h_pow
    _ = X.evalGL γ := by
      show X (simClassOf (γ.val.submatrix e.symm e.symm).toLin') = X (simClassOf γ.val.toLin')
      rw [simClassOf_submatrix]

/-- If (F, F') is a lift with coefficients in Z, then for every finite index set n some
Z-combination of characters of GL_n(k')⋊Gal(k'/k) descends (`New.DescendsTo`) to F over k and to F'
over k'. -/
lemma Lift.hasCommonLift [Finite k'] (h : Lift Z F F') (n : Type*) [Fintype n] [DecidableEq n] :
    HasCommonLift Z F F' n := by
  -- Take the lift in rank `card n` and renumber `n` as `Fin (card n)`.
  obtain ⟨Φ, hΦ, hF, hF'⟩ := h (card n)
  exact ⟨_, comp_mem_virtualChars hΦ _, descendsTo_comp_reindexGL (equivFin n) hF,
    descendsTo_comp_reindexGL (equivFin n) hF'⟩

/-! ### First properties and examples of lifts -/

/-- Suppose Gal(k'/k) is trivial, F' on GL_n(k') is a Z-combination of characters, and F' agrees
with F on GL_n(k). Then some Z-combination of characters of GL_n(k') ⋊ Gal(k'/k) descends
(`New.DescendsTo`) to both F and F'. -/
lemma hasCommonLift_of_gal_trivial [Finite k'] (h_triv : ∀ σ : Gal(k'/k), σ = 1)
    (h : F'.evalGL ∈ virtualChars Z (GL n k'))
    (h_ev : ∀ g : GL n k, F'.evalGL (g.map (algebraMap k k')) = F.evalGL g) :
    HasCommonLift Z F F' n := by
  -- With trivial Galois group, `left` is a homomorphism; pull `F'.evalGL` back along it.
  have h_left_mul (a b : GalSemidirect k k' n) : (a * b).left = a.left * b.left := by
    rw [mul_left, h_triv a.right, map_one, MulAut.one_apply]
  let π : GalSemidirect k k' n →* GL n k' := .mk' left h_left_mul
  -- The only `σ` is `1`, of order one, so `s ^ orderOf σ = inl γ` says that `s` is `inl` of the
  -- image of `γ`, and `π s` is that image; `h_ev` gives the value over `k`.
  have h_desc_k : DescendsTo (F'.evalGL ∘ π) F := by simp_all [π, DescendsTo, DescendsOnCoset]
  have h_desc_k' : DescendsTo (F'.evalGL ∘ π) F' := by simp_all [π, DescendsTo, DescendsOnCoset]
  exact ⟨F'.evalGL ∘ π, comp_mem_virtualChars h π, h_desc_k, h_desc_k'⟩

/-- The constant function 1 lifts to itself, through the trivial character. -/
lemma Lift.lift_constOne : Lift Z (constOne : Hall k) (constOne : Hall k') := by
  intro m
  -- The trivial character takes the value `1` everywhere.
  refine ⟨1, one_mem _, ?_, ?_⟩ <;> simp [DescendsTo, DescendsOnCoset, evalGL]

/-- The unit of the product, the dimension 0 part of the constant function, lifts to itself. -/
@[simp]
lemma Lift.one : Lift (k := k) (k' := k') Z 1 1 := rankPart_of_hasCommonLift (lift_constOne 0)

variable [Finite k] [Finite k']

/-- If `F` lifts to `G` with coefficients in `Z` (`New.Lift`, here with both functions over
`k`, so along the trivial extension `k/k`), then the restriction of `F` to `GL_n(k)` is a
`Z`-combination of characters of `GL_n(k)`. -/
lemma Lift.evalGL_mem_virtualChars (h : Lift Z F G) : F.evalGL ∈ virtualChars Z (GL n k) := by
  obtain ⟨Φ, hΦ, hF, -⟩ := h.hasCommonLift n
  -- The restriction of `Φ` to `GL n k` is `F.evalGL`.
  rw [← DescendsTo.iff_comp_inl_eq_evalGL.mp hF]
  exact comp_mem_virtualChars hΦ inl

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
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalGL_detChar _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

section LabelCharacters

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Hall

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  [IsFaithfulMulChar K T] [Fintype n] [DecidableEq n] {c P : k[X]}

/-- Green's function with label `c` is a character of `GL n k` for every `n`. -/
lemma IsLabel.isChar_labelChar (hc : IsLabel r c) : IsChar ((labelChar T c).evalGL (n := n)) := by
  -- `labelChar T c` is an irreducible character in dimension `r` and vanishes in the others.
  obtain rfl | h_card_ne := eq_or_ne (Fintype.card n) r
  · exact (hc.isIrreducibleChar_labelChar (n := n) T).left
  · have h_zero : (labelChar T c).evalGL (n := n) = 0 := by
      rw [← rankPart_labelChar T hc]
      funext g
      simp [Hall.evalGL, h_card_ne]
    simpa [h_zero] using isChar_of_mem_virtualChars (zero_mem _)

/-- Green's function with label `c` lifts to itself over `ℕ` along the trivial extension `k/k`. This
is `IsLabel.isChar_labelChar` in terms of `Lift`: for each m, Ξ_c on GL_m(k) is an ℕ-combination of
characters. -/
lemma lift_labelChar_self (hc : IsLabel r c) : Lift ℕ (labelChar T c) (labelChar T c) := by
  intro m
  exact hasCommonLift_of_gal_trivial Subsingleton.eq_one
    (hc.isChar_labelChar (n := Fin m) T).mem_virtualChars fun g ↦ by simp

end LabelCharacters

/-!
## Label idempotents and hyperplane sums

For a polynomial `c` over `k`, `New.labelIdem n c` is the element
`e_c = ∑ (Ξ_c(1) / |G|) · conj Ξ_c(g) · g` of `ℂ[G]`, `G = GL_n(k)`, where `Ξ_c` is Green's
character with label `c` (`New.labelChar`); it is `0` unless `c` is a label of degree `|n|`.
-/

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

section LabelTwist

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Hall _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Finite _root_.Finite _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.Function _root_.Function

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Fintype n]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] {c : k[X]} (a : kˣ)

omit [Finite k] in
/-- Scaling the roots of a label `c` of degree `r` (`New.IsLabel`: monic, squarefree, of degree `r`,
with nonzero constant term) by a unit `a` of `k` gives a label of degree `r`. -/
lemma IsLabel.scaleRoots (hc : IsLabel r c) : IsLabel r (c.scaleRoots a) := by
  obtain ⟨h_monic, h_sqfree, h_deg, h_coeff⟩ := hc
  refine ⟨(monic_scaleRoots_iff _).mpr h_monic, ?_, by simpa using h_deg, by simpa using h_coeff⟩
  -- `scaleRootsEquiv a` is a multiplicative isomorphism, so it preserves squarefreeness.
  refine (scaleRootsEquiv a).surjective.forall.mpr fun x hx ↦ (h_sqfree x ?_).map _
  rw [← map_dvd_iff (scaleRootsEquiv a), map_mul]
  exact hx

end LabelTwist

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Shintani.LiftingGreenCharacters
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Shintani lifting of Green's characters along extensions of prime degree

For an extension `k'/k` of finite fields of prime degree, the file shows that Green's characters of
`GL_m` lift from `k` to `k'` by true characters. `New.Hall k` is the ring of complex functions on
similarity classes of square matrices over `k` of all sizes, with parabolic induction as product,
and μ is the inverse of the constant function 1 in it. For a label `c` (monic, squarefree,
`c(0) ≠ 0`), `New.labelChar T c` is the product Ξ_c of Green's functions `New.greenTau T P` over the
irreducible factors `P` of `c`. `thetaChar T q x` is a character of `K` attached to `x` and a field
size `q`; for `x` in `k`, `thetaChar T |k| x` at the norm from `k'` is `thetaChar T |k'| x`.
`New.Lift Z F F'` says that in each rank `m` one `Z`-combination of characters of
`GL_m(k') ⋊ Gal(k'/k)` restricts to `F'` on `GL_m(k')` and is `F` of the norm on the cosets of the
`σ` with fixed field `k` (`New.DescendsTo Φ F` for `F` over `k`; for `F'` over `k'`,
`DescendsTo Φ F'` means `Φ ∘ inl = F'.evalGL`).

## Main definitions and results

* `New.sum_evalGL_prod_eq_zero_iff`: the element `∑ conj (χ g) g` of a parabolically induced
  character `χ` kills a vector `v` if and only if the corresponding sum over the block upper
  triangular matrices kills all translates of `v`.
* `New.exists_isChar_descendsTo_labelChar`: let `P` be irreducible of degree `r = [L : k]`, a label
  (`IsLabel r P`), with a root `x`. Then one character of `GL_r(k') ⋊ Gal(k'/k)` descends both to
  the cuspidal function of `θ_x` times `μ` and to `(-1) ^ r Ξ_P μ` over `k'`. This is used to lift
  `Ξ_P` from `k` to `k'`.
* `New.lift_detChar`: the lift of `χ ∘ det`.
* `New.DescendsTo.card_mul_classInner`: the inner product of two lifts in terms of the inner
  products over `k'` and over `k`.
* `New.shintani_lift_labelChar`: the lift by true characters for any label (`New.IsLabel`: monic,
  squarefree, non-zero constant term).

Notions from other files:
* `New.Hall.evalGL`: for `F : Hall k` and `g : GL n k`, the value of `F` at the similarity class of
  the endomorphism of `n → k` given by `g`.
* `New.blockHom b a`: the homomorphism sending a block upper triangular invertible matrix (for the
  level function `b`) to its diagonal block of level `a`.
* `New.classInner f h`: the inner product of complex functions on a finite set, the average of
  `conj (f g) * h g`; `New.Hall.rankInner n F H` is the same over `GL_n(k)` for functions on
  classes, `F.mulMoebius` is `F` times `μ`, and `New.finMean f` is the average of `f` over a finite
  type.

## Relation to the literature

Known result: Shintani lifting of characters of GL_n(F_q) to an extension field, with the lift
identified for Green's characters. Here the degree is prime, and only Green's characters with
squarefree labels and characters of the determinant are treated. For these, one character of the
semidirect product with the Galois group is the lifted character on GL_n(k'), and on the cosets of
the σ with fixed field k it is the original character at the norm; no bijection of characters is
given. Source: T. Shintani, J. Math. Soc. Japan 28 (1976) 396-414; A. Silberger and E.-W. Zink, J.
Algebra 319 (2008) 4147-4176, Thm 5.1; for tensor induction, Gluck-Isaacs, Illinois J. Math. 27
(1983).

See also `Lib.LocalGL.Green.TauFunctions`.
-/

/-!
## Frobenius reciprocity for parabolically induced characters

A criterion for the element `∑ conj (χ g) g` of a parabolically induced character `χ` to kill a
vector, in terms of the sum over the block upper triangular matrices.
-/

namespace New

open _root_.MonoidAlgebra _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix

attribute [local instance low] Fintype.ofFinite

variable {k n V ι : Type*} [Field k] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]

/-- Let each `F a` be a character in every size (`hF`: the lift from `k` to itself makes each
`(F a).evalGL` an `ℕ`-combination of characters), and let the operators `A g` act on `v` like a
representation of `GL n k` (`hA_mul`). Let `χ` be the induction product of the `F a`, each cut down
to the size of the block of level `a`. Then `∑ g, conj (χ g) • A g v = 0` if and only if, for all
`y`, the sum of `conj (∏ a, F a (p_a)) • A (p * y) v` over the block upper triangular `p` with
diagonal blocks `p_a` vanishes. -/
lemma sum_evalGL_prod_eq_zero_iff [Finite k]
    [LinearOrder ι] (b : n → ι) [Fintype ι] {F : ι → Hall k}
    (hF : ∀ a : ι, Lift ℕ (F a) (F a)) (A : GL n k → Module.End ℂ V) {v : V}
    (hA_mul : ∀ g x : GL n k, A g (A x v) = A (g * x) v) :
    ∑ᶠ g : GL n k,
        star ((∏ a : ι, (F a).rankPart (Fintype.card {i // b i = a})).evalGL g) • A g v = 0 ↔
      ∀ y : GL n k,
        ∑ᶠ p : parabolic b, star (∏ a : ι, (F a).evalGL (blockHom b a p)) • A (p * y) v = 0 := by
  -- Let `ρ` be the representation of `GL n k` on `ℂ[GL n k] / ker L`, `L g = A g v`. Each side says
  -- that a character is orthogonal to that of `ρ`, and Frobenius reciprocity matches the two.
  let L : MonoidAlgebra ℂ (GL n k) →ₗ[ℂ] V :=
    Finsupp.linearCombination ℂ (fun g ↦ A g v) ∘ₗ (coeffLinearEquiv ℂ).toLinearMap
  have h_ker (g : GL n k) : L.ker ≤ L.ker.comap (leftRegular ℂ (GL n k) g) := by
    have h_comm : A g ∘ₗ L = L ∘ₗ leftRegular ℂ (GL n k) g := by aesop
    grw [← LinearMap.ker_comp, ← h_comm, ← L.ker_le_ker_comp (A g)]
  let ρ : Representation ℂ (GL n k) (MonoidAlgebra ℂ (GL n k) ⧸ L.ker) :=
    (leftRegular ℂ (GL n k)).quotient L.ker h_ker
  set χ : GL n k → ℂ := (∏ a, (F a).rankPart (card {i // b i = a})).evalGL
  let κ : parabolic b → ℂ := ∏ a, (F a).evalGL ∘ blockHom b a
  -- `Lift ℕ` is closed under `rankPart` and products, and `Lift ℕ F F` makes `F.evalGL` an
  -- `ℕ`-combination of characters.
  have hχ : IsChar χ := isChar_of_mem_virtualChars (Lift.evalGL_mem_virtualChars
    (univ.prod_hom_rel .one fun a _ _ ↦ .mul (.rankPart_of_hasCommonLift (hF a _))))
  have hκ : IsChar κ := isChar_of_mem_virtualChars
    (prod_mem fun a _ ↦ comp_mem_virtualChars (hF a).evalGL_mem_virtualChars (blockHom b a))
  have h_frob : classInner χ ρ.character = classInner κ (character (ρ.domRestrict (parabolic b))) :=
    classInner_evalGL_prod b F (fun i ↦ mem_univ (b i)) _ ρ.char_conj
  -- `∑ conj (χ g) g` acts as zero in a representation iff `χ` is orthogonal to its character.
  have h_kill : ρ.asAlgebraHom (groupAlgElem (starRingEnd ℂ ∘ χ)) = 0 ↔
      asAlgebraHom (ρ.domRestrict (parabolic b)) (groupAlgElem (starRingEnd ℂ ∘ κ)) = 0 := by
    rw [hχ.asAlgebraHom_groupAlgElem_eq_zero_iff, hκ.asAlgebraHom_groupAlgElem_eq_zero_iff, h_frob]
  -- An element of the group algebra acts as zero in `ρ` iff it kills the class of every `y`.
  have h_iff : (∀ y, ∑ᶠ g, star (χ g) • A (g * y) v = 0) ↔
      ∀ y, ∑ᶠ p : parabolic b, star (∏ a, (F a).evalGL (blockHom b a p)) • A (p * y) v = 0 := by
    simpa [L, ρ, κ, Submodule.linearMap_qext_iff, MonoidAlgebra.lhom_ext'_iff, Subtype.ext_iff,
      LinearMap.ext_ring_iff, ← L.quotKerEquivRange.map_eq_zero_iff, asAlgebraHom_eq_sum,
      finsum_eq_sum_of_fintype]
      using h_kill
  refine Iff.trans ⟨fun h_one y ↦ ?_, fun h_all ↦ ?_⟩ h_iff
  · -- As `χ` is a class function, the case `y = 1` gives all `y`: apply `A y` and conjugate by
    -- `y`.
    have h_apply : A y (∑ᶠ g : GL n k, star (χ g) • A g v) = A y 0 := congrArg (A y) h_one
    rw [finsum_eq_sum_of_fintype, ← (MulAut.conj y).sum_comp]
    simpa [hA_mul, hχ.isClassFunction, finsum_eq_sum_of_fintype] using h_apply
  · -- the case `y = 1` of the right side is the left side
    simpa using h_all 1

end New

/-! ## A Galois-twisted character descending to Green's functions -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.BlockEmbeddings
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Extending columns, block matrices and block embeddings

For an embedding `ι : r ↪ n` of index sets, `New.inclMatrix k ι` has the standard basis vectors
`e (ι j)` as columns. Such a map splits `n` into two blocks, and the file studies the corresponding
block matrices. Over a field, independent columns extend to an invertible matrix. The embedding
`a ↦ diag(a, 1)` of unitary groups of sign matrices is a proper map, and the norm of a block
diagonal matrix is the larger of those of its blocks, for the L² operator norm.

## Main definitions and results

* `New.extendGL`: the embedding g ↦ diag(g, 1); `New.submatrix_extendGL` and
  `New.extendGL_apply_of_notMem_range` give its block g and its rows outside that block.
* `New.rangeParabolic`, `New.mem_rangeParabolic_iff`: the opposite parabolic for the two blocks, and
  its description in entries.
* `New.index_rangeParabolic_mul_card_GL`, `New.index_stabilizer_inclMatrix`: the index of the
  opposite parabolic times |GL_r(R)| is the index of the group that fixes the basis vectors of
  the first block, and over a finite field the latter index is computed.
* `New.residueDatum`: a function of adelic matrices given by their reductions at a family of
  places.
* `New.DiscreteSeries.isProperMap_inl`: the embedding `a ↦ diag(a, 1)` is a proper map.

Notions from other files:
* `New.parabolic`: the subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.U`, `New.U.sum`: U(J) is the group of g with gᴴJg = J; for a block diagonal sum J'' of J
  and J', `New.U.sum` is the homomorphism U(J) × U(J') → U(J'') sending (g,h) to diag(g,h).
-/

noncomputable section

/-!
## Extension of independent columns to an invertible matrix
-/

/-!
## The embedding diag(g, 1), the opposite parabolic and residue data

Here `u : r → n` is a map of index sets, mostly an embedding.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set

variable {r n n' R S ι : Type*} [CommRing R] [CommRing S]

variable {E : Type*} [Field E] [NumberField E]
  {T : Matrix n n' R} [Fintype n] [DecidableEq n]

variable [Fintype r]

attribute [local simp] _root_.GRHReadable.New.extendGL
/-- Outside the image of u, the rows of diag(g, 1) are those of the identity matrix. -/
lemma extendGL_apply_of_notMem_range [DecidableEq r]
    (u : r ↪ n) (g : GL r R) {i : n} (hi : i ∉ range u) (j : n) :
    extendGL u g i j = (1 : Matrix n n R) i j := by
  have h_ne (k : r) : i ≠ u k := fun h ↦ hi ⟨k, h.symm⟩
  simp [extendGL, inclMatrix, Matrix.mul_apply, Matrix.one_apply, h_ne]

/-- The matrix `extendGL u g` has block g on the image of u and agrees with the identity matrix at
every entry whose row index is outside that image. -/
lemma submatrix_extendGL_and_apply_of_notMem_range [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val.submatrix u u = g.val ∧
    ∀ i ∉ range u, ∀ j : n, extendGL u g i j = (1 : Matrix n n R) i j :=
  ⟨submatrix_extendGL u g, fun _ hi ↦ extendGL_apply_of_notMem_range u g hi⟩

attribute [local instance] Prop.linearOrder

end New

/-!
## The block embedding of unitary groups

`New.U.inl` embeds `New.U (New.signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε`, into the group `New.U (New.signMatrix (Sum.elim ε η))` of the concatenated signs, by
`a ↦ diag(a, 1)`.
-/

/-!
## Norms of block diagonal matrices and properness of block embeddings

Two facts on block diagonal matrices; all norms are `L²` operator norms.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.LocalGlobal.LocalFormTypes
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local GL_N(E_w)-action on forms, parahoric types and labels at a split place

This file relates forms on a definite hermitian space `V` to the local theory of `GL_N(E_w)` at a
split place `w`. The action of `GL n (𝒪_w)` on a function on the finite adelic group is then
described through the finite group `GL n (k_w)`, in two ways: by parahoric types and by labels.

## Main definitions and results

* `New.Patching.localFormRep`: the local representation on forms. It is smooth, and the vectors
  fixed by the pro-`p` Iwahori subgroup `New.proIwahori` in the span of the translates of one form
  (`New.cyclicSpan`) are finite-dimensional; both are instances.
* `New.hasHeckePolyAt_iff_localFormRep`: the Hecke polynomial at `w` read in the local
  representation.
* `New.HasParahoricType`: `f` has a parahoric type: the parabolic subgroup with blocks `b` acts
  through characters of the determinant on all blocks but one, and on the remaining block through a
  character of the determinant times a function `F`.
* `New.HasProductLabel`: `f` has a label: the class function of `GL n (k_w)` built from a polynomial
  and characters does not kill `f` (`New.HasLabel`).
* `New.HasParahoricType.hasProductLabel`: a type gives a label.

Notions from other files:
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄; `New.offPartComap` is the open subgroup of G_f
  pulled back along the map replacing the components of an element of G_f at w and w̄ by 1.
* `New.ResField`: The residue field of the completion E_w of E at the finite place w.
* `New.labelChar`: The multiplicative map sending `c` to the parabolic-induction product of the
  class functions attached to the monic irreducible factors of `c`, with multiplicity.

## Relation to the literature

Known; see `Lib.GaloisRep.LocalGlobal.LabelCompatibility` for sources.
-/

namespace New

/-!
## The local representation on forms and its Hecke polynomials

`New.IsEigenform f P` says `f ≠ 0` and `New.HasHeckePolyAt f w hw (P w)` at almost all places of
prime norm; `New.levelSpace π K` is the space of `K`-fixed vectors.
-/

/-! ## Parahoric types and labels at a split place -/

section ParahoricTypeLabel

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.MulChar _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

attribute [local instance low] Fintype.ofFinite

variable {E n M K ρ : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E} [Field K] [Algebra (ResField w) K] [Fintype ρ] [DecidableEq ρ] {s : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL ρ (ResField w)) V}

omit [IsCMField E] in
/-- Let block `0` of the blocks `b` be the image of `e` (`h_block`). Then the map from the
parabolic subgroup of `b` to `GL ρ (ResField w)` that takes block `0`, renumbered along `e`, is
onto: a matrix `x` extends by the identity matrix outside block `0`. -/
private lemma surjective_reindexGL_comp_blockHom_zero {e : ρ ↪ n} {b : n → Fin (s + 1)}
    (h_block : ∀ i : n, b i = 0 ↔ i ∈ Set.range e) :
    Surjective
      ((reindexGL ((Equiv.subtypeEquivRight h_block).trans e.toEquivRange.symm)).toMonoidHom.comp
        (blockHom b 0) : parabolic b →* GL ρ (ResField w)) := by
  intro x
  obtain ⟨h_block0, h_off⟩ := submatrix_extendGL_and_apply_of_notMem_range e x
  refine ⟨⟨extendGL e x, fun _ ↦ ?_⟩, Units.ext h_block0⟩
  grind [one_apply_ne]

/-- Over a perfect field, `a * ∏ l, (X - C (x l))` is separable when `a` is squarefree, the `x l`
are distinct and none of them is a root of `a`. -/
private lemma _root_.GRHReadable.Polynomial.separable_mul_prod_X_sub_C_of_squarefree {F : Type*} [Field F]
    [PerfectField F] {s : ℕ} {a : F[X]} {x : Fin s → F} (ha : Squarefree a) (hx : Injective x)
    (h_root : ∀ l : Fin s, ¬a.IsRoot (x l)) : (a * ∏ l : Fin s, (X - C (x l))).Separable := by
  refine (PerfectField.separable_iff_squarefree.mpr ha).mul (separable_prod_X_sub_C_iff.mpr hx)
    (.prod_right fun l _ ↦ ?_)
  exact ((prime_X_sub_C (x l)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp (h_root l))).symm

/-- A parahoric type gives a label. Let `σ` be a representation of `GL ρ (k_w)` on `V`, `L` an
injective linear map from `V` to functions on the finite adelic group, and `y` a vector not killed
by the idempotent `labelIdem ρ c` (a multiple of `∑ x, star ((labelChar T c).evalGL x) • x`, with
`T` as below; it is zero unless `c` is a label of degree `card ρ`). Let `f` have a parahoric type
with distinct `χ l`: `b` cuts `n` into blocks `0, …, s` and `e` numbers block `0`. An integral `k`
whose reduction is block triangular with block `0` equal to `x` sends `f` to
`∏ l, χ l (det k_(l+1))` times `ψ (det x)` times `L (σ x y)`. Let `T` be
`faithfulChar (ResField w)`, a chosen faithful character of the algebraic closure of `ResField w`
and `a` be `c` with its roots scaled by `charName T ψ`. If no `charName T (χ l)` is a root of `a`,
then `f` has the label `labelChar T a * ∏ l, (χ l ∘ det)` of degree `card ρ`, with blocks `l + 1`
(`New.HasProductLabel`). -/
lemma HasParahoricType.hasProductLabel {f : Gf E n → M → ℂ} {hw : w.IsSplit} {e : ρ ↪ n} {y : V}
    {b : n → Fin (s + 1)} {c : (ResField w)[X]} {ψ : MulChar (ResField w) ℂ}
    {χ : Fin s → MulChar (ResField w) ℂ} (L : V →ₗ[ℂ] Gf E n → M → ℂ) (hL : Injective L)
    (h_idem : σ.asAlgebraHom (labelIdem ρ c) y ≠ 0)
    (h_type : HasParahoricType f hw e b ψ χ fun x : GL ρ (ResField w) ↦ L (σ x y))
    (hχ : Injective χ) :
    let T : MulChar (AlgebraicClosure (ResField w)) ℂ := faithfulChar (ResField w)
    let a : (ResField w)[X] := c.scaleRoots (charName T ψ)
    (h_root : ∀ l : Fin s, ¬a.IsRoot (charName T (χ l)).val) →
    HasProductLabel f hw T (Fintype.card ρ) a χ fun l : Fin s ↦
      Fintype.card {i // b i = l.succ} := by
  -- Frobenius reciprocity (`sum_evalGL_prod_eq_zero_iff`) turns the sum over `GL n` against the
  -- induced character into a sum over the parabolic subgroup. There the characters `χ l` cancel and
  -- `ψ` undoes the scaling of `c`; what is left is, through `L`, the idempotent of `c` applied to
  -- `y`.
  intro T a h_root
  obtain ⟨h_block, h_act⟩ := h_type
  have hc : IsLabel (card ρ) c := by
    by_contra hc
    simp [labelIdem, hc] at h_idem
  have ha : IsLabel (card ρ) a := hc.scaleRoots _
  have ha_sqfree : Squarefree a := by
    obtain ⟨-, h_sqfree, -⟩ := ha
    exact h_sqfree
  let ε : {i // b i = 0} ≃ ρ := (Equiv.subtypeEquivRight h_block).trans e.toEquivRange.symm
  let π : parabolic b →* GL ρ (ResField w) := (reindexGL ε).toMonoidHom.comp (blockHom b 0)
  have h_par (k : intGL n Valued.v.integer) (hk : reduceGL k ∈ parabolic b) :
      rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw k.val) f =
        (∏ l, χ l (blockHom b l.succ ⟨reduceGL k, hk⟩).det.val) •
          ψ (π ⟨reduceGL k, hk⟩).det.val • L (σ (π ⟨reduceGL k, hk⟩) y) :=
    h_act k (π ⟨reduceGL k, hk⟩) hk rfl
  -- A matrix with trivial reduction acts as the identity matrix does.
  have h_ker (k : intGL n Valued.v.integer) (hk : reduceGL k = 1) :
      rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw k.val) f = f := by
    -- by `h_par`, the translate of `f` by `k` depends only on its reduction `1`, so it equals the
    -- translate by `1`, which is `f`.
    simpa [hk, h_par k (by simp [hk])] using (h_par 1 (by simp)).symm
  refine ⟨ha, ?_, ?_, h_ker, fun h_zero ↦ h_idem (hL ?_)⟩
  · -- `a` is squarefree, the `charName T (χ l)` are distinct, and none of them is a root of `a`.
    have h_inj : Injective fun l : Fin s ↦ (charName T (χ l)).val :=
      Units.val_injective.comp ((charName T).injective.comp hχ)
    exact separable_mul_prod_X_sub_C_of_squarefree ha_sqfree h_inj h_root
  · simp [← card_congr (.sigmaFiberEquiv b), sum_univ_succ, card_congr ε]
  -- On `f` the action of integral matrices factors through `GL n (ResField w)`.
  let τ : GL n (ResField w) → intGL n Valued.v.integer := surjInv reduceGL_surjective
  let A (g : GL n (ResField w)) : (Gf E n → M → ℂ) →ₗ[ℂ] Gf E n → M → ℂ :=
    rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw (τ g).val)
  have h_mul (g x : GL n (ResField w)) : A g (A x f) = A (g * x) f := by
    simpa [A, Representation.inv_apply_eq_iff] using
      h_ker ((τ (g * x))⁻¹ * τ g * τ x) (by simp [τ, surjInv_eq])
  -- `Ξ i` is the class function on block `i`.
  let Ξ : Fin (s + 1) → Hall (ResField w) := cons (labelChar T a) fun l ↦ detChar (χ l)
  -- The hypothesis `h_zero`, with the class function written block by block: block `0`, of size
  -- `card ρ`, carries `labelChar T a`, and block `l + 1` carries `detChar (χ l)`.
  have h_blocks : ∑ᶠ g : GL n (ResField w),
      star ((∏ i : Fin (s + 1), (Ξ i).rankPart (card {j // b j = i})).evalGL g) • A g f = 0 := by
    simpa [Ξ, prod_univ_succ, card_congr ε, rankPart_labelChar T ha] using h_zero
  -- Frobenius reciprocity, at the translate by `1`.
  have h_sum : ∑ᶠ p : parabolic b, star (∏ i, (Ξ i).evalGL (blockHom b i p)) • A (p * 1) f = 0 :=
    (sum_evalGL_prod_eq_zero_iff b (F := Ξ)
        (cases (lift_labelChar_self T ha) fun _ ↦ lift_detChar T rfl) A h_mul).mp h_blocks 1
  have h_A (p : parabolic b) : A p f =
      (∏ l, χ l (blockHom b l.succ p).det.val) • ψ (π p).det.val • L (σ (π p) y) := by
    simpa [τ, surjInv_eq] using h_par (τ p) (by simp [τ, surjInv_eq])
  -- Evaluate at a point `(g, m)`.
  ext g m
  let Φ (x : GL ρ (ResField w)) : ℂ := star ((labelChar T c).evalGL x) * L (σ x y) g m
  have h_ev (p : parabolic b) :
      (labelChar T c).evalGL (blockHom b 0 p) = (labelChar T c).evalGL (π p) :=
    congrArg (labelChar T c) (simClassOf_submatrix ε.symm (blockHom b 0 p).val).symm
  have h_det_ne {ι : Type} [Fintype ι] [DecidableEq ι] (φ : MulChar (ResField w) ℂ)
      (u : GL ι (ResField w)) : φ u.val.det ≠ 0 := ((isUnits_det_units u).map φ).ne_zero
  -- Term by term: by `h_A` the factors `star (χ l _) * χ l _` are `1`, and `labelChar T a` is
  -- `labelChar T c` times `ψ ∘ det` (`evalGL_labelChar_mul_det`), so `star (ψ _) * ψ _` is `1` as
  -- well.
  have h_term (p : parabolic b) :
      (star (∏ i, (Ξ i).evalGL (blockHom b i p)) • A (p * 1) f) g m = Φ (π p) := by
    simp [Φ, π, Ξ, a, h_A, h_ev, prod_univ_succ, mul_assoc, star_apply', h_det_ne,
      inv_apply_eq_inv', prod_ne_zero_iff, ← evalGL_labelChar_mul_det hc]
  have h_par_sum : ∑ᶠ p, Φ (π p) = 0 := by
    simpa [finsum_eq_sum_of_fintype, ← h_term, Finset.sum_apply] using congrFun₂ h_sum g m
  -- The projection `π` to the block `0` is onto, so the two averages agree.
  have h_mean : finMean Φ = finMean fun p : parabolic b ↦ Φ (π p) :=
    (finMean_comp_surjective π.toAdditive (surjective_reindexGL_comp_blockHom_zero h_block) Φ).symm
  have h_sum_Φ : ∑ x : GL ρ (ResField w), Φ x = 0 := by
    rw [finMean, finMean, h_par_sum] at h_mean
    simpa [finsum_eq_sum_of_fintype] using h_mean
  -- `L` of the idempotent applied to `y` is, at `(g, m)`, a multiple of the sum of `Φ`, which
  -- vanishes.
  suffices h_or : (labelChar T c).evalGL 1 = 0 ∨
      ∑ x : GL ρ (ResField w), starRingEnd ℂ ((labelChar T c).evalGL x) * L (σ x y) g m = 0 by
    simpa [T, labelIdem, hc, asAlgebraHom_eq_sum, mul_assoc, ← mul_sum] using h_or
  exact .inr h_sum_Φ

end ParahoricTypeLabel

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.LocalGlobal.LabelCompatibility
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame exponents of inertia and local-global compatibility for labelled forms

Let `w` be a finite place of `E` whose residue field `k_w` has order `q`, let `A` be a valuation
subring of an algebraic closure `Ω` lying over `w`, and let `T` be an injective complex-valued
multiplicative character of an algebraically closed extension `K` of `k_w`.

## Main definitions and results

* `New.GaloisRep.IsTameExponent w A T f s a`: the inertial element `s` moves a `(q ^ f - 1)`-th root
  of a uniformiser by the root of unity that `T` reads as `exp (2πi a / (q ^ f - 1))`.
* `New.GaloisRep.IsLabelledAt`: for a polynomial `c` over the residue field, the polynomial with
  roots `ιℓ ((T ^ a) x)` satisfies a given condition at each such `s`. Here `x` runs over the roots
  of `c`, `ιℓ` is the fixed map from `ℂ` to `PadicAlgCl ℓ`, and `T ^ a` is the `a`-th power of the
  character `T`.
* `New.GaloisRep.IsTameExponent.pow_apply_charName`: comparison with the local Artin map, for
  characters of `k_wˣ`.
* `New.GaloisRep.exists_isTameExponent`: exponents exist when `f` is a factorial.
* `New.GaloisRep.Attached.isLabelledAt`: if an eigenform has, at a split place `w`, a type for
  `GL n` of the residue field given by a label (`New.HasProductLabel`: a polynomial `c` of degree
  `d` and characters `χ l` with multiplicities `t l`, where `d + ∑ l, t l` is the rank and the roots
  of `c` and the names of the `χ l` are all distinct), then inertia at `w` acts on the attached
  Galois representation through the tame characters given by the roots of the polynomial of the
  label (`New.GaloisRep.IsLabelledAt`, `New.GaloisRep.IsTameExponent`). The proof uses base changes
  of prime degree in which `w` is inert to reduce to the case where `c` splits into linear factors.
  That case follows from `New.GaloisRep.Attached.local_global_of_eigencharacter` applied to local
  units.

Notions from other files:
* `New.IsPlaceOver A w`: the valuation subring `A` of `Ω` lies over `w`, that is, an integer of `E`
  is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.Cohomology.centrePrime Ω A`: the integers of `Ω` that lie in the maximal ideal of `A`.
* `New.charName T χ`: the unit of `k_w` that names the character `χ` of `k_wˣ`; the map `χ ↦ x_χ` is
  an isomorphism from the character group of `k_wˣ` to `k_wˣ` that depends on `T`.
* `New.GaloisRep.PolyKillsAt r A s Q`: the polynomial `Q` kills `r s` if `ℓ` is a unit at `A`, and
  kills the action of `s` on the periods of `r` if `A` lies above `ℓ`.

## Relation to the literature

Known result: Local-global compatibility at tame level, away from ℓ and at ℓ. Here it is proved only
at split places, for depth-zero types induced from a squarefree type and characters of the
determinant. It is stated as polynomials that kill inertia elements, without the local Langlands
correspondence, and it is reduced by cyclic base change to the case of sorted tame Iwahori
eigencharacters. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura
varieties (2001); Taylor, Yoshida, J. Amer. Math. Soc. 20 (2007); Barnet-Lamb, Gee, Geraghty,
Taylor, Local-global compatibility for l = p, II (2014), Thm 1.1.

See also `Lib.ClassField.Local.ArtinMap`.
-/

/-! ## Tame exponents of inertial elements and inertia acting through labels -/

namespace New.GaloisRep

open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.IsAlgClosed _root_.IsLocalRing _root_.GRHReadable.RingHom _root_.RingHom _root_.algebraMap

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [EmbeddedNumberField E]
  (w : FinPlace E) (A : ClosurePlace)
  {K : Type} [Field K] [Algebra (ResField w) K]
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] (f : ℕ) (s : Gal(Ω/E)) (a : ℕ)

variable {w A f s a}

open _root_.GRHReadable.Nat _root_.Nat

/-- Let `s` have tame exponent `a` at `A` over `w` (`New.GaloisRep.IsTameExponent`), let `K` be
algebraically closed and `T` injective, and let `u` be a local unit whose local Artin symbol is the
class of `s`. Then for every character `χ` of `k_wˣ`, the value of `T ^ a` at the image in `K` of
the unit `charName T χ` of `k_w` that names `χ` is the value of `χ` at the residue of `u`. -/
lemma IsTameExponent.pow_apply_charName {hs_dec : s ∈ decompGroup Gal(Ω/E) A}
    (h_exp : IsTameExponent w A T f s a)
    {u : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ}
    (hu : Valued.v u.val = 1) (h_artin : localArtin Gal(Ω/E) A w u = ⟦⟨s, hs_dec⟩⟧)
    (χ : MulChar (ResField w) ℂ) :
    (T ^ a) ((charName T χ).val : ResField w) = χ (residue (LocInt w) ⟨u, hu.le⟩) := by
  -- Write `q ^ f - 1 = (q - 1) * k`, `ρ` for the reduction map and `θ` for `thetaChar T q x_χ`.
  -- Then `θ` is `χ` on the residue field and `θ (ρ t ^ k) = (T ^ a) x_χ`, so it is enough that
  -- `ρ t ^ k` is the residue of `u`. This is the tame symbol congruence: if `y ^ (q - 1)` is a
  -- uniformiser, then `u ≡ x` at `w` if and only if `s y / y ≡ x` at `A`.
  obtain ⟨hA, hf, -, ρ, π, z, t, hρ_cen, hρ_int, hπ, hz, ht, hT⟩ := h_exp
  obtain ⟨k, hk⟩ : w.q - 1 ∣ w.q ^ f - 1 := w.q.sub_one_dvd_pow_sub_one f
  obtain ⟨x, hx⟩ := algebraMap_ResField_surjective w (residue (LocInt w) ⟨u, hu.le⟩)
  -- as `z ^ k` is a `(q - 1)`-th root of the uniformiser and `u ≡ x` at `w`,
  -- `t ^ k = s (z ^ k) / z ^ k` is congruent to `x` at `A`
  have hzk : (z ^ k) ^ (w.q - 1) = algebraMap E Ω π := by rw [← pow_mul', ← hk, hz]
  have h_cong : t ^ k - algebraMap (𝓞 E) (𝓞 Ω) x ∈ centrePrime Ω A := by
    have h_symbol : A.valuation (s (z ^ k) / z ^ k - algebraMap E Ω x) < 1 :=
      (hA.valuation_sub_lt_one_iff_of_localArtin_eq hπ hu h_artin hzk).1
        (residue_eq_iff_valuation_sub_lt_one.1 hx.symm)
    rw [map_pow, ← div_pow, ← ht] at h_symbol
    exact mem_centrePrime.2 h_symbol
  have h_res : ρ t ^ k = algebraMap (ResField w) K (residue (LocInt w) ⟨u, hu.le⟩) := by
    simpa [← hx, hρ_int, sub_eq_zero] using hρ_cen h_cong
  calc
    _ = thetaChar T (Nat.card (ResField w)) (algebraMap _ K (charName T χ).val) (ρ t ^ k) :=
      (thetaChar_apply_pow T Finite.one_lt_card (algebraMap_pow_card_pred_eq_one _)
        (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hf w.one_lt_q)) (by rwa [card_ResField]) hT).symm
    _ = χ (residue (LocInt w) ⟨u, hu.le⟩) := by rw [h_res, thetaChar_charName]

/-- If `A` lies over `w` and `K` is algebraically closed, the embedding of the residue field of `w`
in `K` extends to a homomorphism `𝓞 Ω →+* K` that kills the centre of `A`. -/
lemma exists_ringHom_centrePrime_le_ker [IsAlgClosed K] (hA : IsPlaceOver A w) :
    ∃ ρ : 𝓞 Ω →+* K, centrePrime Ω A ≤ ker ρ ∧ ∀ x : 𝓞 E,
      ρ (algebraMap (𝓞 E) (𝓞 Ω) x) =
        algebraMap (ResField w) K (algebraMap (𝓞 E) (ResField w) x) := by
  have : (centrePrime Ω A).LiesOver w.asIdeal := hA.centrePrime_liesOver
  let : Field (𝓞 E ⧸ w.asIdeal) := Quotient.field w.asIdeal
  let : Algebra (𝓞 E ⧸ w.asIdeal) K :=
    Algebra.compHom K (Ideal.Quotient.lift w.asIdeal (algebraMap (𝓞 E) (ResField w)) (by simp))
  let j : (𝓞 Ω ⧸ centrePrime Ω A) →ₐ[𝓞 E ⧸ w.asIdeal] K := IsAlgClosed.lift
  exact ⟨j.toRingHom.comp (Ideal.Quotient.mk _), fun t ht ↦ by simp [eq_zero_iff_mem.2 ht],
    fun x ↦ j.commutes (Ideal.Quotient.mk w.asIdeal x)⟩

/-- Let `A` lie over `w`, let `K` be algebraically closed and `T` injective (both are asked by
`IsFaithfulMulChar K T`), and take the level `f !`. Then (a) some element of the inertia group has
tame exponent `1`; (b) every element `s` of the inertia group has a tame exponent `a`, and if `s` is
the chosen generator `hA.tameGenerator` of tame inertia, this `a` is prime to `q ^ f ! - 1`, where
`q = w.q` is the order of the residue field. -/
lemma exists_isTameExponent (hA : IsPlaceOver A w) (f : ℕ) :
    -- (a)
    (∃ s : inertiaGroup Gal(Ω/E) A, IsTameExponent w A T (f)! s.val 1) ∧
    -- (b)
    ∀ s ∈ inertiaGroup Gal(Ω/E) A, ∃ a : ℕ,
      IsTameExponent w A T (f)! s a ∧ (s = hA.tameGenerator → a.Coprime (w.q ^ (f)! - 1)) := by
  -- With `N = q ^ f! - 1` and `z ^ N` a uniformiser, the tame generator `γ` gives a primitive
  -- `N`-th root of unity `ζ = γ z / z`. For some `j` prime to `N`, `T` sends the residue of `ζ ^ j`
  -- to `exp (2πi / N)`; the exponent of `s` is the `a` with `s z / z = (ζ ^ j) ^ a`.
  let N : ℕ := w.q ^ f.factorial - 1
  have hN_res : NeZero (N : ResField w) :=
    ⟨by simp [N, ← card_ResField, f.factorial_ne_zero, NeZero.pos]⟩
  have : NeZero (N : K) := .of_faithfulSMul (ResField w) K N
  have hN : NeZero N := hN_res.of_neZero_natCast
  have hN_val : A.valuation N = 1 := hA.valuation_natCast_eq_one_iff.2 fun hmem ↦
    hN_res.1 (mod_cast algebraMap_ResField_eq_zero.2 hmem)
  obtain ⟨ρ, hρ_cen, hρ_int⟩ := exists_ringHom_centrePrime_le_ker (K := K) hA
  obtain ⟨π, z, hπ, hz, hζ⟩ := hA.exists_isPrimitiveRoot_tameGenerator_smul_div hN_val
  -- `ρ ζ` is again primitive, being a root of the cyclotomic polynomial; `T` is injective
  have hρζ : IsPrimitiveRoot (ρ hζ.toInteger) N := by
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic N ρ]
    exact (isRoot_cyclotomic_iff.2 hζ.toInteger_isPrimitiveRoot).map
  obtain ⟨j, -, hj, hTj⟩ :
      ∃ j < N, j.Coprime N ∧ T (ρ hζ.toInteger) ^ j = Complex.exp (2 * Real.pi * Complex.I / N) :=
    (hρζ.map_of_injective IsFaithfulMulChar.injective).isPrimitiveRoot_iff.1
      (Complex.isPrimitiveRoot_exp N hN.1)
  have hζj : IsPrimitiveRoot ((hA.tameGenerator • z / z) ^ j) N := hζ.pow_of_coprime j hj
  have tame_of_eq (s : inertiaGroup Gal(Ω/E) A) (a : ℕ)
      (hsa : ((hA.tameGenerator • z / z) ^ j) ^ a = s.val z / z) :
      IsTameExponent w A T f.factorial s a :=
    ⟨hA, f.factorial_ne_zero, s.2, ρ, π, z, (hζ.toInteger ^ j) ^ a, hρ_cen, hρ_int, hπ, hz, hsa,
      by simp only [map_pow, hTj, N]⟩
  refine ⟨⟨hA.tameGenerator ^ j, tame_of_eq _ 1 <|
    (pow_one _).trans (inertia_pow_smul_div hA.tameGenerator.2 hN_val hz j).symm⟩, fun s hs ↦ ?_⟩
  -- `s z / z` is an `N`-th root of unity, so a power of `ζ ^ j`
  obtain ⟨a, -, ha⟩ := hζj.eq_pow_of_pow_eq_one (ξ := s z / z) (by simp [div_pow, ← map_pow, hz])
  refine ⟨a, tame_of_eq ⟨s, hs⟩ a ha, fun hs_gen ↦ (hζj.pow_iff_coprime hN.pos a).1 ?_⟩
  rwa [ha, hs_gen]

end New.GaloisRep

/-! ## Local-global compatibility at a split place for a labelled form -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.SelmerHypotheses
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

namespace New.Selmer

open _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Units _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.AutChar.HasWeight

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]

/-! ### The Galois group and the bad places -/

/-- The places dividing `ℓ` and the places above `p₀` or `p₁` are bad places. -/
lemma placesDividing_union_subset_badPlaces :
    placesDividing D.E ℓ ∪ placesAboveM D ⊆ badPlaces D ℓ := by
  intro w hw
  -- A prime ideal contains `ℓ p₀ p₁ N` as soon as it contains one of the factors.
  suffices h_mem : ↑(ℓ * (D.M * D.N)) ∈ w.asIdeal by simpa [badPlaces] using h_mem
  obtain hℓ | ⟨i, hi⟩ := hw
  · simpa using w.asIdeal.mul_mem_right _ hℓ
  · have h_dvd : D.levelPrime i ∣ D.M := by fin_cases i <;> simp [Data.M]
    exact w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ((h_dvd.mul_right D.N).mul_left ℓ)) hi

variable {D ℓ}

/-- For a Frobenius datum `x` whose place `x.place` does not divide `ℓ`, the inverse cyclotomic
character `cyclotomicInv ℓ D.E (PadicAlgCl ℓ)` takes the value `x.place.q`, the norm of `x.place`,
at `x.frob`, a geometric Frobenius at `x.place`. -/
lemma cyclotomicInv_frob (x : FrobeniusDatum D.E) (hℓ : ↑ℓ ∉ x.place.asIdeal) :
    cyclotomicInv ℓ D.E (PadicAlgCl ℓ) x.frob = x.place.q := by
  have h_unit : x.valuationSubring.valuation (ℓ : Ω) = 1 :=
    x.isPlaceOver.valuation_natCast_eq_one_iff.2 hℓ
  simp [cyclotomicInv, ← map_inv, x.isFrob_inv.cyclotomicChar_eq ℓ h_unit]

variable [PadicIso ℓ]

/-! ### Avatars and the cyclotomic character -/

/-- Let `x` be a Frobenius datum whose place does not divide `ℓ`, with the tame part `ψ` of `a`
trivial at the place and at its conjugate, and let `μ` be the avatar of the algebraic Hecke
character `y ↦ a(y / ȳ) υ(y)^{-k} |y|^{j - k/2}`, with `υ` the fixed splitting character. At the
element `g` of the datum, `μ(g^c) μ(g) = cyc(g)^{2j - k}`. -/
lemma avatar_conjGal_mul_frob {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (x : FrobeniusDatum D.E) (hψ : ψ x.place = 1) (hψ_star : ψ (star x.place) = 1)
    (hℓ : ↑ℓ ∉ x.place.asIdeal) :
    (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
      cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob ^ (2 * j - k) := by
  -- `conjGal x.frob` is a Frobenius at `star x.place`. The avatar at a Frobenius is `ιℓ` of the
  -- value of the Hecke character at the uniformiser.
  let coeff : FinPlace D.E → ℂ := heckeCoeff (ha.toAlgebraic k j).val.1 ∅
  -- In the product of the values at `star x.place` and `x.place` the factors from `a.baseChange`
  -- and `υ` cancel.
  have value_mul : coeff (star x.place) * coeff x.place = (x.place.q : ℂ) ^ (k - 2 * j) := by
    have bc_star : a.baseChange.atUniformizer (star x.place) =
      (a.baseChange.atUniformizer x.place)⁻¹ := atUniformizer_star hψ hψ_star
    have value (v : FinPlace D.E) :
        coeff v = a.baseChange.atUniformizer v * (υ.atUniformizer v ^ k)⁻¹ *
          (√v.q : ℂ) ^ (k - 2 * j) := by
      simp [coeff, HeckeChar.atUniformizer, heckeCoeff, toAlgebraic]
    have bc_ne : a.baseChange.atUniformizer x.place ≠ 0 := Units.ne_zero _
    have υ_cancel : υ.atUniformizer (star x.place) * υ.atUniformizer x.place = 1 := by
      rw [mul_comm, upsilon_atUniformizer_mul_star]
    simp [value, bc_star, υ_cancel, field, sq, ← mul_zpow, ← Complex.ofReal_mul]
  have cyc_eq : (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob).val =
      (x.place.q : PadicAlgCl ℓ)⁻¹ := by
    simp [← cyclotomicInv_frob x hℓ, cyclotomicInv]
  have avatar_at : ((ha.toAlgebraic k j).avatar x.frob).val = ιℓ (coeff x.place) :=
    avatar_frob _ x.isPlaceOver hℓ (charUnramifiedAt_toAlgebraic hψ hψ_star k j) x.isFrob_inv
  have avatar_at_star :
      ((ha.toAlgebraic k j).avatar (conjGal x.frob)).val = ιℓ (coeff (star x.place)) :=
    avatar_frob _ x.isPlaceOver.conjPlace_star (by simpa)
      (charUnramifiedAt_toAlgebraic hψ_star (by rwa [star_star]) k j)
      (by simpa using x.isFrob_inv.conjPlace_conjGal)
  ext
  rw [val_mul, avatar_at, avatar_at_star, ← map_mul, value_mul, val_zpow_eq_zpow_val, cyc_eq]
  simp

/-- The ℓ-adic avatar μ of the algebraic Hecke character `a(x / x̄) υ(x)^{-k} |x|^{j - k/2}`
satisfies `μ(g^c) μ(g) = cyc(g)^{2j - k}` for all g. Here `a` is a character of `U(1)` of weight
`e` and tame part `ψ`, `υ` is the fixed splitting character, `cyc` is the cyclotomic character and
`g^c` is `New.conjGal g`. -/
lemma avatar_conjGal_mul_avatar {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (g : Gal(Ω/D.E)) :
    (ha.toAlgebraic k j).avatar (conjGal g) * (ha.toAlgebraic k j).avatar g =
      cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ g ^ (2 * j - k) := by
  -- Both sides are continuous, so by density it suffices to check most Frobenius elements.
  have h_frob : ∀ᶠ x in mostFrobenii D.E,
      (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
        cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob ^ (2 * j - k) := by
    refine eventually_mostFrobenii
      (eventually_notMem_star_notMem ℓ ha.finite_ramification.toFinset) ?_
    intro x ⟨hw, hw_star, hℓ⟩
    have hψ : ψ x.place = 1 := by simpa using hw
    have hψ_star : ψ (star x.place) = 1 := by simpa using hw_star
    exact avatar_conjGal_mul_frob ha k j x hψ hψ_star hℓ
  exact (dense_of_mostFrobenii h_frob).induction (fun _ hg ↦ hg)
    (isClosed_eq (by fun_prop) (by fun_prop)) g

/-- Let `w` be a split place, `A` a place of `Ω`, and `a` a character of `U(1)` whose tame part `ψ`
is trivial at `w̄`. Let `μ` be the avatar of `y ↦ a(y / ȳ) υ(y)^{-k} |y|^{j - k/2}`, with `υ` the
fixed splitting character. Then inertia at `A` acts on `μ` through the label of `ψ w`, the element
of the residue field that names this character (`New.charName`) through
`T = faithfulChar (ResField w)`: an element with tame exponent `i` of level `f` at `A` over `w` is
killed by `X - ι (T^i label)`. -/
lemma isLabelledAt_avatar {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    {w : FinPlace D.E} {A : ClosurePlace} {f : ℕ} (hψ_star : ψ (star w) = 1) (hw : w.IsSplit) :
    let T : MulChar (AlgebraicClosure (ResField w)) ℂ := faithfulChar (ResField w)
    IsLabelledAt A T f (PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A)
      (X - C (charName T (ψ w)).val) := by
  -- Let `s` have tame exponent `y`; it lies in inertia. By
  -- `avatarCompatAt_of_hasPrimitiveRoot5040`, `s` is the Artin image of a local unit `x` and is
  -- killed by `X - C (ιℓ c)`, with `c` the value of the character at `x`. This value is `ψ w` at
  -- the residue of `x`, which `IsTameExponent.pow_apply_charName` expresses by the label.
  intro T s y hy
  have ⟨hA, _, hs, _⟩ := hy
  obtain ⟨-, -, weil⟩ := avatarCompatAt_of_hasPrimitiveRoot5040 (ha.toAlgebraic k j) hA
  obtain ⟨x, hx : Valued.v x.1 = 1, hxs,
      (kills : PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A s
        (X - C (ιℓ ((ha.toAlgebraic k j).val.1 (locIdele w x) : ℂ))))⟩ :=
    weil s 0 bot_le (inv_mem hs)
  have value : ((ha.toAlgebraic k j).val.1 (locIdele w x) : ℂ) =
      (T ^ y) (algebraMap _ (AlgebraicClosure (ResField w)) (charName T (ψ w)).val) := by
    rw [hy.pow_apply_charName _ hx hxs (ψ w)]
    simp [toAlgebraic, ha.baseChange_finPart_locIdele hw hψ_star hx,
      charUnramifiedAt_upsilon w x hx, hx]
  -- The only root of `X - C (charName T (ψ w))` is that name.
  simpa [T, value] using kills

end New.Selmer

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

/-!
## The normalising character, lift settings, main summands and representations of a type

Conventions: a label is a polynomial over the residue field at a place of `O.chosenPlace`.

* `New.Selmer.normalizingAvatar`, `New.Selmer.normalizingAvatar_eq_of_isFrob_inv`,
  `New.Selmer.normalisedRep`: the normalising character, its Frobenius values, and the twist of a
  representation by it.
-/

section AptTupleDefs

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ] {r n : Type}
  {m : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### The normalising character -/

omit [DecidableEq n] in
/-- The value of the normalising character `New.Selmer.normalizingAvatar O` at `s` when `s⁻¹` fixes
a place `A` over `w ∤ ℓ` and acts there as the `d`-th power of Frobenius: it is the `d`-th power of
the image under the fixed isomorphism `ιℓ` of the inverse of `O.charW.frobValue r w`, the value at a
uniformiser at `w` of the Hecke character of `W` made from `O.charW`, times `q_w ^ (card r / 2)`. -/
lemma normalizingAvatar_eq_of_isFrob_inv {O : DescentPair D.E r n} {w : FinPlace D.E}
    {A : ClosurePlace} (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal) (d : ℕ) {s : AbsGal D}
    (hs : IsFrob A (w.q ^ d) s⁻¹) :
    normalizingAvatar O s = ιℓ (O.charW.frobValue r w)⁻¹ ^ d := by
  -- `s` is the local Artin symbol of some `z` of valuation `exp (-d)`. Off `ℓ` the avatar at `s` is
  -- `ιℓ` of the character at `z`. The character is unramified, so this is the `d`-th power of its
  -- value at the uniformiser `uniformizer w`, and that value unfolds to `frobValue⁻¹`.
  obtain ⟨z, hz : Valued.v z.val = WithZero.exp (-(d : ℤ)), h_art⟩ :=
    hA.exists_localArtin_eq_of_isFrob_pow hs
  let θ := (HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0
  have h_unif : ((θ.val.1 (locIdele w (uniformizer w)) : ℂˣ) : ℂ) = (O.charW.frobValue r w)⁻¹ := by
    -- Both sides are the same product of values of `O.charW`, `υ` and `√q_w`.
    simp [θ, frobValue, AutChar.spaceChar, HasWeight.toAlgebraic, HeckeChar.atUniformizer]
    ring
  have h_unr : CharUnramifiedAt θ.val.1 w :=
    HasWeight.charUnramifiedAt_toAlgebraic (by simp) (by simp) _ _
  rw [avatar_localArtin _ hA (.inl hℓ) h_art, h_unr.apply_locIdele_eq_zpow z, hz]
  simp [θ, ← h_unif]

/-! ### Scaled type polynomials -/

end AptTupleDefs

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

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.AttachedRepresentations
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lift settings and conjugate self-duality of attached Galois representations

This file shows that good tuples of labels form lift settings with the descent pairs of the data.
It also shows that, for a main pair, the constant label `X - 1` forms a lift setting for the lift
from `U(1)`. It bounds the `ℓ`-adic valuation of `p_i ^ d - 1` and gives basic facts on lattices
in a representation. It proves that representations attached to Hecke eigenforms are conjugate
self-dual. It also shows that representations of a type arise from labelled eigenforms and are
preserved by twisting with avatars.

## Main definitions and results

* `New.Selmer.isConjSelfDual_of_attached`: a Galois representation `r` of rank `n` attached to a
  Hecke eigenform (`New.GaloisRep.Attached`) satisfies `New.Selmer.IsConjSelfDual`. In particular,
  tr r(g^c) = χ(g)^(n-1) tr r(g⁻¹) with χ = `New.Selmer.cyclotomicInv`. The Hecke operators at w and
  w̄ are dual (`New.heckeSplit_dual`), which gives the relation for most Frobenii. It passes to
  every g along the filter `New.mostFrobeniiAt`.
* `New.Selmer.isRepOfType_of_hasProductLabel`: the representation attached to a labelled eigenform
  is a representation of a type.

Notions from other files:
* `New.Data.descentPair`: The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r,
  V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`.
* `New.Data.CriticalPair.IsMainPair`: A pair `p = (p.character, z)` with `p.character` of weight
  `-c` is a main pair for `j` if the index type `RankOneIndex z` has `2 z` elements and `2 ≤ z`
  (`HasLiftRank`), `m < z ≤ r`, `1 ≤ j ≤ m`, the tame part of `p.character` is `D.chiMLocal ^ j`
  (`D.chiMLocal` the tame character of the data), and `w_j + r - t ≤ c ≤ w_j` at every infinite
  place, with `w_j = D.liftWeight j`.
* `New.Selmer.IsConjSelfDual`: `R` is continuous, has non-degenerate trace form, and is conjugate
  self-dual up to twist on traces, tr R(g^c) = χ(g)^(t-1) tr R(g⁻¹), with `g^c = c g c`
  (`New.conjGal`) and χ = `New.Selmer.cyclotomicInv`.
* `New.Selmer.IsLiftSetting`: the descent pair `O` with the labels `c` is a lift setting for the
  twist `ϑ`.
* `New.Selmer.IsRepOfType`: `R` is a conjugate self-dual representation of level `S`, and inertia
  at the chosen places acts through the roots of the labels `c`.

## Relation to the literature

For sources see `Lib.GaloisRep.Main.OddRank`, `Lib.PadicHodge.Crystalline.Regularity` and
`New.Congruences.GaloisRepresentations.RowsFromEigensystems`.
-/

noncomputable section

/-! ## Conjugate self-duality of attached representations -/

section ConjugateSelfDual

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Filter _root_.Fintype _root_.GRHReadable.New.GaloisRep

/-- Let a nonzero `f` in rank `k + 1` be spherical at the split place `w` with Hecke polynomial
`Q w` and at `star w` with Hecke polynomial `Q (star w)` (`New.HasHeckePolyAt`). Then the constant
coefficient of `Q w` times the `k`-th coefficient of `Q (star w)` is `q ^ k` times the linear
coefficient of `Q w`, where `q` is the order of the residue field at `w`. -/
lemma New.Selmer.coeff_zero_mul_coeff_star {P : Parameters} {D : Data P} {n M : Type} [Fintype n]
    [DecidableEq n] {f : Gf D.E n → M → ℂ} (hf : f ≠ 0) {Q : FinPlace D.E → ℂ[X]} {k : ℕ}
    (h_card : card n = k + 1) {w : FinPlace D.E}
    (hQw : ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (Q w))
    (hQw_star : ∃ hw' : star (star w) ≠ star w, HasHeckePolyAt f (star w) hw' (Q (star w))) :
    (Q w).coeff 0 * (Q (star w)).coeff k = w.q ^ k * (Q w).coeff 1 := by
  -- `s j` and `u j` are the eigenvalues of the `j`-th Hecke operators at `w` and at `star w`.
  obtain ⟨hw, h_sph, s, hQs, hs⟩ := hQw
  obtain ⟨hw', h_sph', u, hQu, hu⟩ := hQw_star
  let σ := rightRegular ℂ (Gf D.E n) (M → ℂ)
  -- By `heckeSplit_dual`, for `card n = i + j` the `i`-th operator at `star w` followed by the
  -- scalar matrix `uniformizer w` is the `j`-th operator at `w`. For `i = 0` that scalar acts on
  -- `f` by `s (k + 1)`; then `i = 1` relates the eigenvalues.
  have h_rel (i j : ℕ) : card n = i + j →
      σ (ofSplitPlace hw (.scalar n (uniformizer w))) (heckeSplit σ hw' i f) =
        heckeSplit σ hw j f :=
    heckeSplit_dual hw i j h_sph (v_uniformizer _)
  have h_top := h_rel 0 (k + 1) (by omega)
  rw [heckeSplit, heckeGL_zero ((mem_sphericalAt_iff _).1 h_sph')] at h_top
  have h_one : u 1 * s (k + 1) = s k := by
    simpa [σ, smul_left_inj, smul_smul, hf, h_top, hs, hu] using h_rel 1 k (by omega)
  have h_zero : (Q w).coeff 0 = (-1) ^ (k + 1) * (w.q : ℂ) ^ (k + k.choose 2) * s (k + 1) := by
    simp [hQs, h_card, Nat.choose]
  have h_first : (Q w).coeff 1 = (-1) ^ k * (w.q : ℂ) ^ k.choose 2 * s k := by
    simp [hQs, h_card]
  have h_star : (Q (star w)).coeff k = -u 1 := by simp [hQu, h_card]
  rw [h_zero, h_first, h_star, ← h_one]
  ring

/-- Let f be an eigenform in rank n for the system Q of Hecke polynomials (`New.IsEigenform`), and
let r be an ℓ-adic Galois representation attached to Q. Then r satisfies
`New.Selmer.IsConjSelfDual`: it is continuous, has non-degenerate trace form, and is conjugate
self-dual on traces, tr r(cgc) = cyc(g)^{1−n} tr r(g⁻¹) for all g, with c complex conjugation and
cyc the cyclotomic character. -/
lemma New.Selmer.isConjSelfDual_of_attached {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters}
    {D : Data P} {n M : Type} [Fintype n] [DecidableEq n] {f : Gf D.E n → M → ℂ}
    {Q : FinPlace D.E → ℂ[X]} {r : GalRep ℓ D.E n} (h_eigen : IsEigenform f Q)
    (hr : Attached Q r) : IsConjSelfDual (card n) r := by
  -- With `card n = k + 1`, compare the coefficients of degree `0`, `1` and `k`, first for the
  -- Hecke polynomials at `w` and `star w`, then, in the limit, for characteristic polynomials.
  refine ⟨hr.continuous, hr.isTraceNondeg, fun g ↦ ?_⟩
  rcases h_card : card n with _ | k
  · -- In rank `0` both traces vanish.
    simp_all [card_eq_zero_iff]
  -- `conjGal` is a homeomorphism that carries Frobenius elements at `w` to Frobenius elements at
  -- `star w`, so `r`, read through `conjGal`, is attached to the system `w ↦ Q (star w)`.
  have h_open : Topology.IsOpenEmbedding (conjGal (E := D.E)) :=
    (Homeomorph.mk ⟨_, _, conjGal_conjGal, conjGal_conjGal⟩).isOpenEmbedding
  have h_conj : Attached (fun w : FinPlace D.E ↦ Q (star w)) r conjGal := by
    refine ⟨hr.continuous, hr.isTraceNondeg, h_open.isOpenMap, fun η hη ↦ ?_⟩
    refine (eventually_mostFrobenii_of_isOpenEmbedding h_open star
      (hr.eventually_norm_coeff_le hη)).mono fun y hy x hx ↦ ?_
    -- If `conjGal x` is Frobenius at `y.place`, then `x` is Frobenius at `star y.place`.
    let y' : FrobeniusDatum D.E :=
      ⟨star y.place, conjPlace y.valuationSubring, x, by simp [y.prime_q],
        y.isPlaceOver.conjPlace_star, by simpa [← hx] using y.isFrob_inv.conjPlace_conjGal⟩
    exact hy y' (by simp [y']) hx x rfl
  -- For most Frobenius elements `w` is prime to `ℓ`, so `cyclotomicInv` takes the value `w.q`, and
  -- `coeff_zero_mul_coeff_star` applies.
  have h_ev : ∀ᶠ y in mostFrobenii D.E, ιℓ ((Q y.place).coeff 0) * ιℓ ((Q (star y.place)).coeff k) =
      cyclotomicInv ℓ _ (PadicAlgCl ℓ) y.frob ^ k * ιℓ ((Q y.place).coeff 1) := by
    refine eventually_mostFrobenii
      (h_eigen.2.and <| (eventually_notMem_star_notMem ℓ ∅).and
        (star_injective.tendsto_cofinite h_eigen.2))
      fun y ⟨h_eig, ⟨_, _, hℓ⟩, h_eig'⟩ ↦ ?_
    have h_coeff := congrArg ιℓ
      (coeff_zero_mul_coeff_star h_eigen.1 h_card (h_eig y.prime_q) (h_eig' (by simp [y.prime_q])))
    simpa [cyclotomicInv_frob y hℓ] using h_coeff
  -- Along Frobenius elements tending to `g`, the coefficients tend to those of the characteristic
  -- polynomials.
  have h_lim : (r g).val.charpoly.coeff 0 * (r (conjGal g)).val.charpoly.coeff k =
      cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ k * (r g).val.charpoly.coeff 1 := by
    have h_left := h_conj.tendsto_charpoly_coeff (conjGal g) k
    rw [conjGal_conjGal] at h_left
    exact tendsto_nhds_unique_of_eventuallyEq ((hr.tendsto_charpoly_coeff g 0).mul h_left)
      ((tendsto_mostFrobeniiAt fun x : Gal(Ω/D.E) ↦ cyclotomicInv ℓ D.E (PadicAlgCl ℓ) x ^ k).mul
        (hr.tendsto_charpoly_coeff g 1))
      (h_ev.filter_mono inf_le_left)
  -- Up to sign these coefficients are `det (r g)`, the trace of `r (conjGal g)`, and `det (r g)`
  -- times the trace of `r g⁻¹`; the determinant cancels.
  have h_inv : (r g).val.charpoly =
      (-1) ^ card n * C (r g).val.det * (r g).val⁻¹.charpolyRev := by
    simpa using (r g⁻¹).val.charpoly_inv
  have h_zero : (r g).val.charpoly.coeff 0 = (-1) ^ (k + 1) * (r g).val.det := by
    simp [h_inv, h_card, coeff_zero_eq_eval_zero]
  have h_star : (r (conjGal g)).val.charpoly.coeff k = -(r (conjGal g)).val.trace := by
    simp [trace_eq_neg_charpoly_nextCoeff, nextCoeff, h_card]
  have h_first : (r g).val.charpoly.coeff 1 =
      (-1) ^ (k + 1) * (r g).val.det * -(r g⁻¹).val.trace := by
    rw [h_inv, h_card, ← C_1, ← C_neg, ← C_pow, ← C_mul, coeff_C_mul]
    simp
  rw [h_zero, h_star, h_first] at h_lim
  refine mul_left_cancel₀ (a := (-1) ^ (k + 1) * (r g).val.det)
    (by simp [GeneralLinearGroup.det_ne_zero]) ?_
  rw [add_tsub_cancel_right]
  linear_combination -h_lim

end ConjugateSelfDual

/-!
## Representations of a type under conjugate places, twists, and labelled eigenforms

How the property `New.Selmer.IsRepOfType` of an `ℓ`-adic Galois representation `R` arises and how it
is preserved.

* `New.Selmer.IsRepOfType.twist_avatar`: `IsRepOfType` is preserved, with shifted twist, jumps and
  labels, by twisting with the avatar of an algebraic Hecke character whose tame part is `1` off the
  chosen places.
-/

namespace New.Selmer

open _root_.NumberField _root_.NumberField.IsCMField _root_.NumberField.InfinitePlace _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Period

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n m : Type} [Fintype r] [DecidableEq r] [Fintype n] [Fintype m] [DecidableEq m]

omit [PadicIso ℓ] in
/-- If the trace form on the image of `R` is non-degenerate, so is that on the image of its dual
`R'`, `g ↦ (R g⁻¹)ᵀ`. -/
lemma isTraceNondeg_transpose_inv {R R' : GalRep ℓ D.E m} (h_nondeg : IsTraceNondeg R)
    (h_eq : ∀ g : AbsGal D, R' g = transposeGL (R g⁻¹)) : IsTraceNondeg R' := by
  intro x hx h_trace
  -- Transposition carries the span of the image of `R'` into that of `R`.
  have hx' : xᵀ ∈ span (PadicAlgCl ℓ) (Set.range fun g : AbsGal D ↦ (R g).val) :=
    span_mono (by simp [h_eq, -map_inv, Set.range_subset_iff])
      (apply_mem_span_image_of_mem_span (transposeLinearEquiv m m _ (PadicAlgCl ℓ)).toLinearMap hx)
  refine transpose_eq_zero.1 (h_nondeg _ hx' fun g ↦ ?_)
  simpa [h_eq, ← trace_transpose_mul x] using h_trace g⁻¹

/-- Composing a complex embedding `σ` with complex conjugation replaces each jump `u` of a weight
`κ` in rank `k` (`New.jumps`) by `k - 1 - u`. -/
lemma count_jumps_comp_star (κ : Weight D.E) (k : ℕ) (σ : D.E →+* ℂ) (u : ℤ) :
    (jumps κ k (σ.comp starRingAut.toRingHom)).count u =
      (jumps κ k σ).count (-u - -(k.pred : ℤ)) := by
  have h_conj : σ.comp starRingAut.toRingHom = ComplexEmbedding.conjugate σ :=
    Eq.symm (isConj_complexConj D.E σ)
  simp only [h_conj, jumps, Multiset.count_map, Nat.pred_eq_sub_one]
  congr! 2
  grind [Φ_mk_eq_or_star_eq, mk_conjugate_eq, Multiset.mem_range]

/-- Let `R` be conjugate dual with twist `1 - k` and of finite type at the conjugate `conjPlace A`
of the place `A`. Then (a) `R` is of finite type at `A`; (b) if `R` has the jumps of a weight `κ` in
rank `k` at the conjugate place, it has them at `A`; (c) a polynomial that kills an inertial `s` at
the conjugate place kills `conjGal s⁻¹` at `A`.

A case of the compatibility of Weil–Deligne representations and Hodge–Tate weights with duals and
conjugation (Fontaine). -/
theorem isFiniteTypeAt_and_hasJumpsAt_of_conjPlace {R : GalRep ℓ D.E m} {k : ℕ} {A : ClosurePlace}
    (h_dual : IsConjSelfDual k R) (h_fin : IsFiniteTypeAt R (conjPlace A)) :
    -- (a)
    IsFiniteTypeAt R A ∧
    -- (b)
    (∀ κ : Weight D.E, HasJumpsAt R (conjPlace A) (jumps κ k) → HasJumpsAt R A (jumps κ k)) ∧
    -- (c)
    ∀ s ∈ inertiaGroup Gal(Ω/D.E) (conjPlace A), ∀ Q : (PadicAlgCl ℓ)[X],
      PolyKillsAt R (conjPlace A) s Q → PolyKillsAt R A (conjGal s⁻¹) Q := by
  -- `R ∘ conjGal` is conjugate to the twisted dual `r'` of `R`, as both have a nondegenerate trace
  -- form and their traces agree. So it suffices to pass each local clause at the conjugate place
  -- from `R` to `r'`; above `ℓ` this uses the dot product, which pairs `r'` and `R` into a power
  -- of the cyclotomic character.
  let Rdual : GalRep ℓ D.E m := .mk' (fun g ↦ transposeGL (R g⁻¹)) (by simp [Units.ext_iff])
  let r' := twistByChar (cyclotomicCharIn _ Ω ℓ ^ k.pred)⁻¹ Rdual
  have h_nondeg : IsTraceNondeg r' :=
    (isTraceNondeg_transpose_inv (R' := Rdual) h_dual.nondeg fun g : AbsGal D ↦ rfl).twist _
  have h_normal : IsTraceNondeg (R.comp conjGal) :=
    h_dual.nondeg.comp conjGal ⟨fun _ _ _ ↦ ⟨_, conjGal_conjGal _⟩⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : GL m (PadicAlgCl ℓ), ∀ g, (r' g).1 * Pm = Pm * (R (conjGal g)).1 :=
    h_nondeg.exists_conj_of_trace_eq _ (AlgHom.id (PadicAlgCl ℓ) (Matrix m m (PadicAlgCl ℓ)))
      h_normal.hasSemiprimeSpan
      (by simp [r', Rdual, h_dual.trace_conj, Units.smul_def, cyclotomicInv])
  -- The local clauses pass from `r'` at the conjugate place to `R` at `A`.
  obtain ⟨fin_of, jump_of, poly_of⟩ :
      (IsFiniteTypeAt r' (conjPlace A) → IsFiniteTypeAt R A) ∧
      (Pm.val * Pm.inv = 1 → ∀ {rel : ℕ → ℕ → Prop} {J : (D.E →+* ℂ) → Multiset ℤ},
        JumpsRelAt r' (conjPlace A) rel (fun σ : D.E →+* ℂ ↦ J (σ.comp starRingAut.toRingHom)) →
          JumpsRelAt R A rel J) ∧
      ∀ s ∈ Set.univ, ∀ {Q : (PadicAlgCl ℓ)[X]},
        PolyKillsAt r' (conjPlace A) s Q → PolyKillsAt R A (conjGal s) Q :=
    local_clauses_of_retract (A := A) cmConj starRingAut.toRingHom (by simp) (by simp [conjGal])
      (Homeomorph.mk ⟨_, _, conjGal_conjGal, conjGal_conjGal⟩).isOpenEmbedding Filter.univ_mem
      (fun g _ ↦ hPm g) Pm.inv_val
  -- Above `ℓ`, compare `r'` and `R` on the decomposition group through the pairing.
  let dot := dotProductEquiv (PadicAlgCl ℓ) m
  have h_pair [H : PadicPlaceEmbedding D.E (conjPlace A) ℓ]
      (g : decompGroup Gal(Ω/D.E) (conjPlace A)) (x y : m → PadicAlgCl ℓ) :
      dot (decompRep r' (conjPlace A) g x) (decompRep R (conjPlace A) g y) =
        (χ g ^ (-k.pred : ℤ)).1 • dot x y := by
    simp [dot, r', Rdual, H.cyclotomicGp_eq_cyclotomicChar, mulVec_transpose, ← dotProduct_mulVec,
      @Algebra.smul_def ℤ_[ℓ], Units.smul_def]
  have h_jump (H : PadicPlaceEmbedding D.E (conjPlace A) ℓ) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ])
      (u : ℤ) :
      jump (decompRep r' (conjPlace A)) γ u = jump (decompRep R (conjPlace A)) γ (-u - -k.pred) :=
    jump_eq_of_pairing h_fin.2 dot _ h_pair
  have h_adm (H : PadicPlaceEmbedding D.E (conjPlace A) ℓ) :
      IsPotentiallyCrystalline (decompRep r' (conjPlace A)) ∧ ∀ {s Q}, IsWeilPair (H.toGp s) 0 →
        IsKilledBy (decompRep R (conjPlace A)) s 0 Q →
        IsKilledBy (decompRep r' (conjPlace A)) s⁻¹ 0 Q :=
    h_fin.2.of_pairing le_rfl _ dot h_pair
  refine ⟨fin_of ⟨fun hℓ ↦ ?_, @fun H ↦ (h_adm H).1⟩, fun κ h ↦ ?_, fun s hs Q h ↦ ?_⟩
  · -- Away from `ℓ` the cyclotomic character is trivial on inertia.
    filter_upwards [h_fin.1 hℓ] with s h_triv hs
    simp [r', Rdual, h_triv hs, cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hs hℓ, Units.ext_iff]
  · refine jump_of Pm.val_inv fun H γ τ hτ u ↦ ?_
    rw [h_jump H, ← h hτ]
    -- Conjugating the embedding replaces each jump `u` of the weight by `k - 1 - u`.
    exact count_jumps_comp_star κ k _ u
  · refine poly_of _ trivial ⟨fun hℓ ↦ ?_, @fun H _ n hn ↦ ?_⟩
    · -- Away from `ℓ`, `r' s⁻¹` is the transpose of `R s` for `s` in inertia.
      have h_transpose := congrArg transpose (h.1 hℓ)
      simpa [r', Rdual, cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hs hℓ, aeval_eq_sum_range,
        transpose_sum]
        using h_transpose
    · -- An inertial element has Weil degree `0`, so `n = 0`.
      cases (ℓ.pow_right_inj Fact.out).1
        (hn.eq_pow_of_isFrob (H.isWeilPair_zero_iff.2 (inv_mem hs)))
      apply (h_adm H).2 hn.inv (@h.2 H _ _ hn.inv)

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.RowsAndColumnsFromLabels
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Main summands and conjugate self-dual representations from type polynomials

Let `O` be a descent pair (`New.DescentPair`) with type polynomials `c` in a lift setting
(`New.Selmer.IsLiftSetting`). This file describes inertia on representations of a type for `O` and
on representations attached to its eigenforms.

* `New.Selmer.exists_inertiaGroup_isInertiaSpectrum`: inertia elements above the primes
  `D.levelPrime 0` and `D.levelPrime 1` are killed by polynomials whose roots are roots of unity of
  controlled order (`New.Selmer.IsInertiaSpectrum`).
* `New.Selmer.IsRepOfType.isMainSummandLike`: a representation of a type of rank `card r` and empty
  level, with jumps as in `New.Selmer.IsMainSummandWeights`, is a main summand
  (`New.Selmer.IsMainSummandLike`).
* `New.Selmer.isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure`: a representation attached to an
  eigenform of parahoric type at the auxiliary places (`New.Selmer.HasTwistParahoricType`) has no
  monodromy above `ϑ.Q` and its conjugates, and a quadratic polynomial kills inertia there.
* `New.Selmer.normalisedRep_quadratic_on_inertia`: its normalised representation satisfies the same
  quadratic relation on inertia above `ϑ.Q` and its conjugates.

Notions from other files:
* `New.Selmer.IsLiftSetting O c ϑ`: the places of `O` are the chosen places above `D.levelPrime 0`,
  `D.levelPrime 1` and those of `ϑ.Q`, its character is a power of `D.chiMLocal` times `ϑ.tamePart`,
  and `c` are type polynomials of degree `card r`.
* `New.Selmer.IsRepOfType O k J c S R`: `R` is a conjugate self-dual representation of given level
  (`New.Selmer.IsConjSelfDualOfLevel`: on traces `R^c ≅ R^∨(1 - k)`, with Hodge–Tate jumps `J` and
  local conditions off the level `S` and above `ℓ M`), and inertia at the chosen places acts through
  the roots of the type polynomials `c` over the residue fields.
* `New.ClosurePlace`: a place of the algebraic closure `Ω` of `ℚ`, that is, a valuation subring;
  `conjPlace A` is the complex conjugate place, and `AbsGal D` is `Gal(Ω/D.E)`.
* `New.Data.IsChosen`: a place of `D.E` is chosen if it divides `D.piM`, an integer whose product
  with its conjugate is `M = D.levelPrime 0 * D.levelPrime 1`.
* `New.GaloisRep.PolyKillsAt R A s P`: `P` kills `s` at the place `A`, that is, `P (R s) = 0` off
  `ℓ`, and an analogue for Weil pairs (`New.Period.IsKilledBy`) above `ℓ`.
* `New.Selmer.scaledTypePoly`: the scaled type polynomial, `c i` with its roots multiplied by the
  element of the residue field that names the character `(O.tamePart w)⁻¹`, `w = O.chosenPlace i`.
* `New.ellVal`: the `ℓ`-adic valuation with values in `[0, ∞]`.
* `New.Data.Twist`: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every
  place of its set `Q`.

## Relation to the literature

See `New.Congruences.GaloisRepresentations.RowsFromEigensystems` for related work.
-/

namespace New.Selmer

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.Fact _root_.IsAlgClosed

attribute [local instance low] Fintype.ofFinite
open _root_.Multiset hiding card
open scoped _root_.NumberField

variable {ℓ : ℕ} [hp : ThePrime ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

variable [PadicIso ℓ]
  {O : DescentPair D.E r n} {ϑ : D.Twist}
  {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}

/-- Let `ϑ` be a twist, that is, a tame Hecke character with tame part `ϑ.tamePart` non-trivial on
its set of places `ϑ.Q`, and let `ϑ.invAvatar` be the `ℓ`-adic avatar of `ϑ⁻¹`, the Galois character
with values in `ℚ̄_ℓ` obtained through the fixed isomorphism `ιℓ : ℂ ≅ ℚ̄_ℓ`. Let `A` be a place of
`Ω = ℚ̄` not over `ℓ`, let `w` be a place in `ϑ.Q` different from its conjugate `star w`, with
residue field `k` of order `q`, and let `T = faithfulChar k` be the fixed injective character of the
algebraic closure of `k`. Let `s` have tame exponent `a` of level `f` at `A` over `w`: `s` is in
inertia, and `T` sends the residue of `s z / z` to `exp (2πi / (q ^ f - 1)) ^ a` for a
`(q ^ f - 1)`-th root `z` of a uniformiser. Then `ϑ.invAvatar` sends `s` to `ιℓ ((T ^ a) x⁻¹)`,
where `x` is the unit of `k` that corresponds to the character `ϑ.tamePart w` under the isomorphism
`charName T`. -/
lemma invAvatar_eq_of_isTameExponent {w : FinPlace D.E} (hw : w ∈ ϑ.Q) (h_split : star w ≠ w)
    {A : ClosurePlace} (h_val : A.valuation ℓ = 1) {s : AbsGal D} {f a : ℕ}
    (ha : IsTameExponent w A (faithfulChar (ResField w)) f s a) :
    ϑ.invAvatar (ℓ := ℓ) s = ιℓ ((faithfulChar (ResField w) ^ a)
      (algebraMap (ResField w) (AlgebraicClosure (ResField w))
        (charName (faithfulChar (ResField w)) (ϑ.tamePart w)).val)⁻¹) := by
  have h_star : ϑ.tamePart⁻¹ (star w) = 1 := by simp [ϑ.tamePart_eq_one _ (ϑ.star_notMem w hw)]
  -- the avatar, as a one-dimensional representation, is labelled by `X - x⁻¹` at `w`
  have h_kill : aeval
      ((GeneralLinearGroup.scalar (Fin 1)).comp
        (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar s).val
      ((((X - C (charName (faithfulChar (ResField w)) (ϑ.tamePart⁻¹ w)).val).aroots
        (AlgebraicClosure (ResField w))).map fun x ↦
          X - C (ιℓ ((faithfulChar (ResField w) ^ a) x))).prod : (PadicAlgCl ℓ)[X]) = 0 :=
    (isLabelledAt_avatar (ℓ := ℓ) ϑ.hasWeight.inv 0 0 h_star h_split ha).1 h_val
  -- on `1 × 1` scalar matrices this says that the avatar takes the value `ιℓ ((T ^ a) x⁻¹)`
  simpa [algebraMap_eq_diagonal, funext_iff, Data.TameChar.invAvatar, sub_eq_zero] using h_kill

omit [PadicIso ℓ] in
/-- If `ϑ.Q` is auxiliary (`IsAuxiliary`) for the places dividing `ℓ p₀ p₁ N` (`badPlaces D ℓ`),
then no place `w` of `ϑ.Q` or of its conjugate divides `ℓ`, that is, `ℓ ∉ w.asIdeal`. -/
lemma natCast_notMem_of_mem_conjClosure (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {w : FinPlace D.E}
    (hwQ : w ∈ Set.conjClosure ϑ.Q) : (ℓ : 𝓞 D.E) ∉ w.asIdeal := by
  have h_bad {v : FinPlace D.E} (hv : v ∈ placesDividing D.E ℓ) : v ∉ ϑ.Q :=
    fun hvQ ↦ (hQ v hvQ).1 (placesDividing_union_subset_badPlaces D ℓ (.inl hv))
  exact fun hw ↦ hwQ.elim (h_bad hw) (h_bad (star_mem_placesDividing.2 hw))

/-- Let `c` be a lift setting (`IsLiftSetting`) for the descent pair `O` and `ϑ`: the places
`O.twistPlace i` are those of `ϑ.Q`, and `O.tamePart` agrees with `ϑ.tamePart` there. Let `ϑ.Q` be
auxiliary for the places dividing `ℓ * D.levelPrime 0 * D.levelPrime 1 * D.N` (`badPlaces D ℓ`): its
places have prime norm, and neither they nor their conjugates are bad. Let `R` be attached
(`Attached`) to the Hecke polynomials `H` of an eigenform `f`. Suppose that at each `O.twistPlace i`
the form `f` has the parahoric type of `O`: block triangular integral matrices act through
`O.tamePart⁻¹` of the determinant of the block indexed by `r`. Let `A` lie over a place `w` in
`Set.conjClosure ϑ.Q`. Then `R` has finite type at `A`. Also `(X - a s) (X - 1)` kills each `s` in
the inertia group of `A`, where `a = ϑ.invAvatar` is the `ℓ`-adic avatar of `ϑ⁻¹`. -/
lemma isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure [DecidableEq n] [Nonempty n]
    (hc : IsLiftSetting O c ϑ) (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q)
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
    {R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)} (he : IsEigenform f.val H) (hR : Attached H R)
    (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) {w : FinPlace D.E}
    (hwQ : w ∈ Set.conjClosure ϑ.Q) {A : ClosurePlace} (hA : IsPlaceOver A w) :
    IsFiniteTypeAt R A ∧
      ∀ s ∈ inertiaGroup (AbsGal D) A, PolyKillsAt R A s ((X - C (ϑ.invAvatar s)) * (X - 1)) := by
  -- At a place of `Q` inertia acts through `1` and the tame character of `ϑ.tamePart⁻¹`; duality
  -- carries both clauses to the conjugate places.
  wlog hw : w ∈ ϑ.Q generalizing w A with at_Q
  · have hw_star : star w ∈ ϑ.Q := hwQ.resolve_left hw
    obtain ⟨h_fin_conj, h_poly⟩ := at_Q (.inl hw_star) hA.conjPlace_star hw_star
    obtain ⟨h_fin, -, h_dual⟩ :=
      isFiniteTypeAt_and_hasJumpsAt_of_conjPlace (isConjSelfDual_of_attached he hR) h_fin_conj
    refine ⟨h_fin, fun s hs ↦ ?_⟩
    have hs_conj : conjGal s⁻¹ ∈ inertiaGroup (AbsGal D) (conjPlace A) := by simpa using hs
    have h_av : ϑ.invAvatar (ℓ := ℓ) (conjGal s⁻¹) = ϑ.invAvatar s := by
      simp [eq_inv_of_mul_eq_one_left (avatar_conjGal_mul_avatar _ 0 0 s), Data.TameChar.invAvatar]
    have h_kill : PolyKillsAt R (conjPlace A) (conjGal s⁻¹)
        ((X - C (ϑ.invAvatar s)) * (X - 1)) := by
      rw [← h_av]
      exact h_poly _ hs_conj
    simpa using h_dual _ hs_conj _ h_kill
  obtain ⟨i, rfl⟩ : ∃ i : O.TwistIndex, O.twistPlace i = w := by
    rw [hc.toLevelPlaces_eq]
    exact ⟨⟨w, hw⟩, rfl⟩
  let K : Type := AlgebraicClosure (ResField (O.twistPlace i))
  let T : MulChar K ℂ := faithfulChar _
  have h_val : A.valuation ℓ = 1 :=
    hA.valuation_natCast_eq_one_iff.2 (natCast_notMem_of_mem_conjClosure hQ hwQ)
  -- `D.chiMLocal` is trivial at `Q`, so there `O.tamePart = D.chiMLocal ^ j * ϑ.tamePart` is
  -- `ϑ.tamePart`
  have h_tamePart : O.tamePart (O.twistPlace i) = ϑ.tamePart (O.twistPlace i) := by
    obtain ⟨j, -, hj⟩ := hc.exists_tamePart_eq_chiMLocal_zpow_mul
    obtain ⟨-, h_not_chosen, -⟩ := D.normQ_mem_and_notMem_of_mem_Q _ hwQ
    simp [hj, D.chiMLocal_eq_one_of_not_isChosen h_not_chosen]
  have h_split : star (O.twistPlace i) ≠ O.twistPlace i := isSplit_twistPlace O i
  -- block `0` is empty, so its label is `1`, whose idempotent does not kill `f`
  obtain ⟨t, h_lab⟩ : ∃ t : Fin 2 → ℕ,
      HasProductLabel f.val h_split T (card Empty) 1 ![1, (ϑ.tamePart (O.twistPlace i))⁻¹] t := by
    have h_idem : (1 : Representation ℂ _ _).asAlgebraHom
        (labelIdem (k := ResField (O.twistPlace i)) Empty 1) f.val ≠ 0 := by
      simp [he.1, labelIdem, IsLabel, asAlgebraHom_eq_sum, Hall.evalGL]
    have h_lab := (h_type i).hasProductLabel 1 Function.injective_id h_idem
      (by simp [h_tamePart, ϑ.tamePart_ne_one, hw]) (by simp)
    exact ⟨_, by simpa only [scaleRoots_one, map_one, Units.val_one, h_tamePart] using h_lab⟩
  obtain ⟨h_fin, -, h_labelled⟩ := hR.isLabelledAt f.prop he h_lab hA
  refine ⟨h_fin, fun s hs ↦ ?_⟩
  -- with `a` the tame exponent of `s`, the roots of the label give the eigenvalues of `s`
  obtain ⟨a, ha, -⟩ := (GaloisRep.exists_isTameExponent T hA (card Empty)).2 s hs
  refine ⟨fun _ ↦ h_fin.aeval_eq_zero_of_roots h_val hs (h_labelled ha) _ ?_, fun {L} ↦ ?_⟩
  · -- the roots of the label are `1` and the name of `(ϑ.tamePart)⁻¹`, whose images are the roots
    -- of the quadratic
    rw [invAvatar_eq_of_isTameExponent hw h_split h_val ha]
    simp +contextual [or_imp, T, K, eval_multiset_prod, sub_eq_zero]
  · -- `A` is not above `ℓ`, so no embedding in `ℚ̄_ℓ` induces it
    obtain ⟨⟨h_comap, -⟩, -⟩ := L.inducesPlace
    rw [← h_comap] at h_val
    exact absurd h_val (valuation_comap_intQpBar_lt_one L.e).ne

/-- Let `c` be a lift setting (`IsLiftSetting`) for the descent pair `O` and the twist `ϑ`: the
places `O.twistPlace i` are those of `ϑ.Q`. Let `ϑ.Q` be auxiliary for the set `badPlaces D ℓ` of
places dividing `ℓ * D.M * D.N`: its places have prime norm, and they and their conjugates are not
bad. Let `f ≠ 0` have Hecke polynomial `H w` at almost all places `w` of prime norm (`IsEigenform`),
and the parahoric type of `O` at each `O.twistPlace i`: block triangular integral matrices act
through `O.tamePart⁻¹` of the determinant of the block indexed by `r`. Let `R` be attached to `H`:
for each `η > 0` and most Frobenius elements, the coefficients of the characteristic polynomial are
within `η` of those of `ιℓ (H w)`. Let `u = normalisedRep O R` be the twist of `R` by
`normalizingAvatar O`, the avatar of a Hecke character made from the inverse of the character
`O.charW` of the hermitian space of `O`. Then `(u g - a g) (u g - 1) = 0` for `g` in inertia above
`ϑ.Q` and its conjugates, where `a = ϑ.invAvatar` is the `ℓ`-adic avatar of `ϑ⁻¹`. -/
lemma normalisedRep_quadratic_on_inertia_oai [DecidableEq n] [Nonempty n] (hc : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)}
    {H : FinPlace D.E → ℂ[X]} {R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)} (he : IsEigenform f.val H)
    (hR : Attached H R) (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) :
    ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalisedRep O R g).val - ϑ.invAvatar g • 1) * ((normalisedRep O R g).val - 1) = 0 := by
  -- On inertia away from `ℓ` the normalising character is trivial, so it is enough that
  -- `(X - ϑ.invAvatar s) * (X - 1)` kills `s` on `R`.
  rintro s ⟨w, hwQ, A, hA, hs⟩
  have hℓ : (ℓ : 𝓞 D.E) ∉ w.asIdeal := natCast_notMem_of_mem_conjClosure hQ hwQ
  obtain ⟨-, h_kill⟩ := isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure hc hQ he hR h_type hwQ hA
  have h_aeval : aeval (R s).val ((X - C (ϑ.invAvatar s)) * (X - 1) : (PadicAlgCl ℓ)[X]) = 0 :=
    (h_kill s hs).1 (hA.valuation_natCast_eq_one_iff.2 hℓ)
  simpa [Units.smul_def, normalizingAvatar_eq_of_isFrob_inv hA hℓ 0 (inv_mem hs), Algebra.smul_def]
    using h_aeval

end New.Selmer
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia_oai := @GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia_oai
