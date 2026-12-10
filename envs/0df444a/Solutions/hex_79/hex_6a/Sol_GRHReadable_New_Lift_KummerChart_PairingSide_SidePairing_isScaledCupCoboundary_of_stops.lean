-- Prove2me | solution 1 for GRHReadable.New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:48:23.153067+00:00
-- url     : https://prove2.me/submissions/da5fed03-eaaf-4193-ba53-2709b1a50639

import Mathlib
import Definitions.hex_f3.hex_80.Def_GRHReadableT143
import Theorems.hex_23.hex_d7.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_exists_isSafePath_of_stop
import Theorems.hex_ee.hex_34.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isSafeMoveSnd_of_killsCokernel

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCyclotomic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition and inertia groups, and cyclotomic characters at Frobenii and inertia

This file studies decomposition and inertia groups of valuation subrings in a Galois group, and the
values of cyclotomic characters at Frobenius elements and on inertia groups. For a valuation subring
`A` of `Ω`, `New.decompGroup Γ A` is the stabiliser of `A`. `New.inertiaGroup Γ A` consists of the
elements of `New.decompGroup Γ A` that act trivially modulo the maximal ideal.
`New.cyclotomicCharMod Ω N : Γ →* (ZMod N)ˣ` and `New.cyclotomicChar Ω l : Γ →* ℤ_[l]ˣ` give the
action on the `N`-th roots of unity and on the roots of unity of `l`-power order, and
`New.IsFrob A q σ` says that `σ` preserves `A` and acts as `x ^ q` modulo its maximal ideal.

## Main definitions and results

* `New.cyclotomicCharMod_eq_iff`: the value at `g` is `a` iff `g • ζ = ζ ^ a` whenever `ζ ^ N = 1`.
* `New.IsFrob.cyclotomicCharMod_eq`, `New.IsFrob.cyclotomicChar_eq`: the value at a Frobenius for
  `q` is `q`, away from `N` or `l`; the case `q = 1` is inertia. The reason is
  `New.eq_of_val_sub_lt_one`: distinct `N`-th roots of unity stay distinct modulo the maximal ideal.
* `New.cyclotomicCharMod_surjective`: for the Galois group of `New.Ω` over `ℚ`, the character modulo
  `N` is onto.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Decomposition and inertia groups in a Galois group

Here `Γ` is the Galois group of `Ω / K` (`New.IsProGalois`) and `A` is a valuation subring of `Ω`.
-/

/-!
## Cyclotomic characters modulo N and ℓ-adic at Frobenii and inertia

Here a group `Γ` acts on a field `Ω` by ring automorphisms. `A N = 1` says that `N` is a unit of
`A`.
-/

namespace New

open _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.ZMod _root_.HasEnoughRootsOfUnity _root_.PadicInt _root_.Units _root_.rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

/-- Let `Ω` be algebraically closed of characteristic `0`, let `A` be a `ℤ_l`-module (here not the
valuation subring) and `f : A → B` additive with image killed by `l ^ r` (`h_kill`). Then
`f (χ_l(σ) • x) = χ_{l^r}(σ) • f x`, where `χ_l` is the `l`-adic and `χ_{l^r}` the mod `l ^ r`
cyclotomic character. -/
lemma map_cyclotomicChar_smul {A B : Type*} [AddCommGroup A] [Module ℤ_[l] A] [AddCommGroup B]
    (f : A →+ B) (r : ℕ) (h_kill : ∀ x : A, l ^ r • f x = 0) (x : A) :
    f ((cyclotomicChar Ω l σ).val • x) =
      (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val • f x := by
  -- Write the value of `cyclotomicChar` as its residue plus a multiple of `l ^ r`, which `f` kills.
  obtain ⟨c, hc⟩ : (l : ℤ_[l]) ^ r ∣
      (cyclotomicChar Ω l σ).val - (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val :=
    (pow_dvd_cyclotomicChar_sub_iff r).mpr zmod_eq_natCast_val
  rw [eq_add_of_sub_eq hc, add_smul, mul_smul]
  norm_cast
  simp [h_kill]

open _root_.IntermediateField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.IsCyclotomicExtension

/-! ### Roots of unity and the cyclotomic field -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.Ainf
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.OFlat end GRHReadable.New.Period.OFlat
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring A_inf, the elements ε, μ, τ, ξ, the kernel of θ and adic completeness

`G_p` is the absolute Galois group of `ℚ_p`, and `O_C` is the ring of integers of `ℂ_p`. Fontaine's
ring `A_inf = W(O^♭)` is built from the tilt `O^♭` of `O_C`, together with Fontaine's map
`θ : A_inf → O_C`, the Frobenius `φ`, and an action of `ℕ × G_p`.

## Main definitions and results

* `New.Period.OFlat`, `New.Period.CFlat`: the tilt O^♭ of O_C and its fraction field;
  `New.Period.Ainf`, `New.Period.WittCFlat`: their rings of Witt vectors; `New.Period.theta`:
  Fontaine's θ : A_inf → O_C.
* `New.Period.epsPow`: a homomorphism s ↦ ε^s from ℚ to O^♭ that untilts to primitive roots of
  unity; `New.Period.tau` = [ε^(1/p)] − 1, `New.Period.mu` = [ε] − 1, `New.Period.xi` with ξ τ = μ.
* `New.Period.FrobGal` = ℕ × G_p acts on O^♭ and A_inf, (n, g) as φⁿ g. Groups acting on O^♭ also
  act on C^♭ and W(C^♭). `New.Period.frobEnd` is φ.
* `New.Period.theta_eq_zero_iff_xi_dvd`: the kernel of `θ` is generated by `ξ`.
* `New.Period.mu_dvd_of_theta_frobEnd`: `μ` divides every element killed by all `θ φ ^ j`.
  `New.Period.tau_dvd_of_theta_frobEnd` gives the same for `τ` when only `j ≥ 1` is assumed.
* `New.Period.Ainf.isAdicComplete_span_pair`: `A_inf` is adically complete for the ideal of any two
  non-units.

Notions from other files:
* `New.actionOfHoms`: The action of a monoid M on a ring B by ring endomorphisms given by a family
  f(m) with f(1) the identity and f(ab) = f(a)∘f(b).
* `New.Variety.tiltMap`: For a ring homomorphism f: R → R', the induced ring homomorphism between
  the inverse limits of R/p and R'/p along x ↦ x^p.
* `New.shiftDiff`: For π in R, the operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in an R-module.
* `New.Variety.IsAbsIntegrallyClosed`: A ring is absolutely integrally closed if every monic
  polynomial of positive degree over it has a root.
* `PreTilt.untilt`: The multiplicative map x ↦ x^♯ from the tilt of a ring R to R.
* `New.ThePrime p`: The class saying that the natural number p is prime.

## Relation to the literature

Known; see `Lib.PadicHodge.PeriodRings.DeRhamPeriods` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Fontaine's ring A_inf from the tilt of O_C, with Frobenius and Galois actions -/

/-!
## The kernel of θ on A_inf and divisibility by ξ, μ and τ

The method is successive approximation: a claim is checked modulo `p`, on the constant coefficient
in the valuation ring `O^♭`, and then lifted.
-/

section ThetaKernel

open _root_.WittVector _root_.IsLocalRing _root_.MulSemiringAction _root_.GRHReadable.New.Variety _root_.ZMod _root_.GRHReadable.Set _root_.Set

variable {p : ℕ} [ThePrime p]

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

/-! ### Witt vectors over a perfect ring: lifting from the reduction modulo `p` -/

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period.Witt _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.RingHom _root_.RingHom _root_.PadicComplex _root_.Pi _root_.GRHReadable.New.Period.OFlat _root_.NeZero _root_.Fact _root_.SModEq _root_.IsUltrametricDist

/-- In W(k), the power p ^ m divides `a - c` if and only if `a` and `c` have the same first
`m` Witt coordinates. -/
lemma Witt.pow_dvd_sub_iff_coeff_eq {m : ℕ} :
    (p : WittVector p k) ^ m ∣ a - c ↔ ∀ i < m, a.coeff i = c.coeff i := by
  rw [← mem_span_singleton, mem_span_p_pow_iff_le_coeff_eq_zero,
    le_coeff_eq_iff_le_sub_coeff_eq_zero]

/-! ### The actions of Frobenius and Galois, units, and generators of the kernel of `θ` -/

open _root_.GRHReadable.New.Period.Ainf _root_.Multiplicative

/-! ### The elements `ξ`, `μ`, `τ` under `φ`, `θ` and reduction, and the kernel of `θ` -/

/-! ### Adic separation of `O^♭` and divisibility by `μ` and `τ` -/

/-! ### Primes and adic completeness of `A_inf` -/

end ThetaKernel

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartExistence
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OFlat end GRHReadable.New.Period.OFlat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt coefficients, the Frobenius group action and existence of Kummer charts

Let Λ = `New.Lift.WittFq f` be the ring of Witt vectors of the field with p^f elements inside O^♭,
with p implicit, and let θ be Fontaine's map from A_inf to O_C. The group ℤ × Γ acts on O^♭, A_inf
and W(C^♭), where (n, g) acts as φ^n j(g) and φ is the bijective Frobenius. A local field is given
by `Γ : GroupOverGp p`, a group with a homomorphism j = `toGp` to `Gp p` of open image; the field is
the subfield of ℚ̄_p fixed by the image. Every such field has a Kummer chart: a chart
S = Λ⟦z⟧ ⊂ A_inf with a subgroup Γ' of Γ of index prime to p, such that j(Γ') fixes Λ and θ(z) and
moves z to every [ε]^l z.

## Main definitions and results

* `New.Lift.wittToQpBar`: the restriction of θ to Λ, with values in the algebraic closure of
  `ℚ_[p]`; it is injective (`New.Lift.wittToQpBar_injective`).
* `New.Lift.FrobGroup`: the group ℤ × Γ, with Frobenius `New.Lift.FrobGroup.φ`.
* `New.Lift.KummerChart`: a Kummer chart; `New.Lift.KummerChart.IsUnramified`: it is unramified.
* `New.Lift.exists_kummerChart`: every such field has a Kummer chart, with ef the degree of the
  field.

Notions from other files:
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.
* `New.Lift.Chart`: A Λ-algebra map Λ[[X]] → A_inf with image S, sending X to a non-unit Teichmüller
  lift z and a series X^e A + p, A a unit, to an element E that generates ker θ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` and `Lib.PadicHodge.PeriodRings.DeRhamPeriods`
for sources.
-/

noncomputable section

namespace New.Lift

/-! ## Embedding the Witt coefficients in ℚ̄_p by θ -/

/-! ## Frobenius and Galois actions, and Teichmüller roots of unity -/

section FrobeniusGroup

open _root_.GRHReadable.New.Period _root_.WittVector _root_.MulSemiringAction _root_.HasEnoughRootsOfUnity _root_.GRHReadable.New.Period.OFlat

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {f : ℕ+}

/-! ### The action of ℤ × Γ -/

lemma phi_smul_wittCFlat (x : WittCFlat) : FrobGroup.φ • x = WittVector.frobenius x := by
  -- both sides act on coefficients, by two ring maps of the fraction field that agree on `OFlat`
  have h_coeff : toRingHom (FrobGroup Γ) CFlat FrobGroup.φ = _root_.frobenius CFlat p :=
    IsFractionRing.ringHom_ext (A := OFlat) (by simp [frobenius_def, phi_smul_oFlat, frobEnd_apply])
  rw [frobenius_eq_map_frobenius, ← h_coeff]
  rfl

/-! ### Teichmüller roots of unity -/

end FrobeniusGroup

/-!
## Existence of Kummer charts

Here z = [u] is the Teichmüller lift of some u in O^♭, and `epsTilt` is ε = (1, ζ_p, ζ_{p²}, …).

* `New.Lift.exists_smul_teichmuller_eq`: the compactness step from roots of π to compatible towers
  of roots.
-/

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.BlochKato
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bloch–Kato crystalline cocycles: reduction modulo p^m, rank and vanishing

Let `T` be a finite free `ℤ_[p]`-module of rank d with an action `ρ` of a group Γ, and let
j = `𝒥.toGp`, given by the structure `𝒥 : New.Period.OverGp Γ p`, map Γ with open image of index n
to the absolute Galois group `New.Gp` of ℚ_p. The Bloch–Kato cocycles
Z_f(T) = `New.Period.crysCocycles ρ` are the maps Γ → T that become coboundaries over the period
ring B = `New.Period.Bmax`. χ = `New.Period.χ` is the cyclotomic character `New.cyclotomicGp`
composed with j. The file proves basic properties of Z_f(T), builds admissible extensions from
crystalline cocycles of potentially crystalline representations, studies reduction modulo p^m, and
computes the rank of Z_f(T) and its vanishing.

## Main definitions and results

* `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`: for potentially crystalline T, in a
  ℤ_p-basis of T, an automorphism of B_dR^ι that makes the action of Γ coordinatewise and carries
  (B_dR^+)^ι to the lattice given by the jumps of T.
* `New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`: the extension of a trivial
  module by T given by cocycles in `New.Period.crysCocycles` is admissible along the same filter as
  T (`New.Period.IsAdmissible`).
* `New.Period.IsPotentiallyCrystalline.reducedCocycle`: for an equivariant additive map `q` from `T`
  to a discrete module `V` with kernel `p ^ m T`, the map sending a crystalline cocycle `c` to the
  continuous cocycle `q ∘ c`.
* `New.Period.crysCocycles.finrank_eq`: for potentially crystalline T, Z_f(T) is finitely generated
  over ℤ_p of rank d + n·(number of negative Hodge–Tate jumps).
* `New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`: for potentially crystalline T
  with positive jumps, Z_f(T) is torsion modulo coboundaries.
* `New.Period.crysCocycles.apply_eq_zero_of_cyclotomicGp`: let Γ act through χ^(−a) with a ≥ 0. Then
  crystalline cocycles vanish where the action is trivial. When a = 0 we also need j(s) to lie in
  inertia.

Notions from other files:
* `New.Period.IsPotentiallyCrystalline`: the elements of Bmax ⊗ T fixed by all g with j(g) near 1
  span Bmax ⊗ T over Bmax.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.DiscreteModule.HoldsCorestrictions`: for a discrete Γ-module V, an open subgroup U of Γ and
  groups of cocycles Y′ ≤ Z¹(U, V) and Y ≤ Z¹(Γ, V), the group Y contains every coboundary and a
  corestriction of each y in Y′: there is a cocycle F with values in the functions Γ/U → V whose
  Shapiro image is y and whose sum over Γ/U lies in Y.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over Q̄_p (zero
  if infinite) of the γ-semilinear f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.

## Relation to the literature

Known result: Bloch–Kato finite local condition, rank formula. Here it is treated on cocycles of a
lattice in a potentially crystalline representation. The rank is counted from the fundamental exact
sequence. Local duality is not treated in this file, only the reduction of crystalline cocycles
modulo p^m. Source: S. Bloch, K. Kato, L-functions and Tamagawa numbers of motives, Grothendieck
Festschrift I (1990), Prop. 3.8, Cor. 3.8.4; J. Bellaïche, An introduction to the conjecture of
Bloch and Kato, Clay Summer School notes (2009), Prop. 2.8, Thm 2.1.
-/

noncomputable section

/-!
## Crystalline cocycles: functoriality, coboundaries and saturation

* `New.Period.crysCocycles.comp_mem`: an equivariant map carries crystalline cocycles to crystalline
  cocycles.
* `New.Period.crysCocycles.coboundary_mem`, `New.Period.crysCocycles.apply_mul`: `crysCocycles ρ`
  contains the coboundaries and, for `T` free over `ℤ_p`, consists of cocycles.
* `New.Period.crysCocycles.mem_of_smul_mem`: `crysCocycles ρ` is saturated in the maps Γ → T.
-/

namespace New.Period.crysCocycles

open _root_.Module _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {p : ℕ} {Γ R R' T T' : Type*}
  {c : Γ → T} [ThePrime p] [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T']
  [Module R' T'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [OverGp Γ p]
  {ρ : Representation R Γ T} {σ : Representation R' Γ T'}

/-- The coboundary `g ↦ g x - x` of an element `x` of T is a crystalline cocycle. -/
lemma coboundary_mem (x : T) : (fun g : Γ ↦ ρ g x - x) ∈ crysCocycles ρ :=
  ⟨1 ⊗ₜ x, by simp [tensorAction, tmul_sub]⟩

end New.Period.crysCocycles

namespace New.Period

/-!
## Hodge bases and cocycle extensions of potentially crystalline representations

* `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`: a basis of B_dR ⊗ T adapted to the Hodge
  filtration in which the action of Γ is coordinatewise.
* `New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`,
  `New.Period.jump_extensionRep_le`: the extension of a trivial module by T given by crystalline
  cocycles is admissible, and its Hodge–Tate jumps u ≠ 0 are at most those of T.
* `New.Period.crysCocycles.eventually_eq_pow_smul`: a crystalline cocycle is divisible by p^m near
  1, for every m.
-/

/-!
## Crystalline cocycles modulo p^m: continuity and corestriction

In the main results of this section, `𝒥.toGp` is an open embedding and `T` is potentially
crystalline.
-/

section CocycleReduction

open _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.Period.crysCocycles _root_.PadicInt _root_.LinearMap _root_.LE _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Topology
variable {p : ℕ} [ThePrime p]
  {Γ R T μ : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup μ] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (hj : IsOpenEmbedding 𝒥.toGp)

/-- An additive map `f` from a `ℤ_[p]`-module to the `p ^ n`-th roots of unity turns multiplication
by the cyclotomic character of `g` into the Galois action of `g`. -/
lemma map_cyclotomicGp_smul [Module ℤ_[p] μ] (f : μ →+ DiscreteUnits (PadicAlgCl p)) {n : ℕ}
    (h : ∀ x : μ, p ^ n • f x = 0) (x : μ) (g : Gp p) :
    f ((cyclotomicGp g).val • x) = unitsRep g (f x) := by
  -- On `p ^ n`-torsion both sides are multiplication by the cyclotomic character modulo `p ^ n`.
  calc _ = (cyclotomicCharMod (PadicAlgCl p) (p ^ n) g).1.val • f x :=
         map_cyclotomicChar_smul f n h x
    _ = unitsRep g (f x) := (cyclotomicCharMod_eq_iff_unitsRep.1 zmod_eq_natCast_val (h x)).symm

variable (h : IsPotentiallyCrystalline ρ) {S : Type} [CommRing S] {V : DiscreteModule S Γ}
  {q : T →+ V} {m : ℕ}

lemma nsmul_zmodPowToUnits (x : QuotSpan ((p : ℤ_[p]) ^ m)) : p ^ m • zmodPowToUnits m x = 0 := by
  rw [← map_nsmul, Selmer.nsmul_quot_eq_zero, map_zero]
  exact dvd_rfl

end CocycleReduction

end New.Period

/-!
## Bloch–Kato cocycles: rank, finiteness and vanishing

The rank comes from the fundamental exact sequence of p-adic periods.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Classes of Galois lattices, pairings and local duality for crystalline cocycles

The file studies classes of Galois lattices given by admissibility, allowed Hodge–Tate jumps and
polynomials that kill inertia. It shows how a class changes under twisted duals, tensor products and
jointly injective maps. It also defines pairings `Y × L → ℤ/p^m(1)` and the extensions of `O` by
`(Y ⊗ L)^∨(1)` that they give. At `ℓ`, it proves local duality statements for potentially
crystalline lattices: a perfect `ℤ_[ℓ]`-pairing of a lattice with its dual, the sizes of the
crystalline cocycles modulo `ℓ ^ m` and a divisibility of indices. Here Z_f denotes the crystalline
cocycles `New.Period.crysCocycles`.

## Main definitions and results

* `New.Lift.InClass`: the class of lattices given by admissibility, allowed jumps and polynomials
  that kill inertia.
* `New.Lift.Pairing`: an `O(1)`-valued form on `Y ⊗ L` whose coboundary is `p ^ m` times a
  crystalline cocycle.
* `New.Lift.cupOrthogonal`: the functions `Γ → L` whose cup products with crystalline cocycles of
  the lattices of a class are coboundaries.
* `New.Lift.dualDefect`: the length of the crystalline cocycles of `L` modulo those in
  `New.Lift.cupOrthogonal`.
* `New.Period.IsPotentiallyCrystalline.index_mul_index_dual`: the sizes of Z_f(L) and Z_f(L') modulo
  `ℓ ^ m`.
* `New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal`: a divisibility of indices from
  local Tate duality, which bounds the cocycles of `L / ℓ ^ m` orthogonal to a subgroup of Z_f(L').

Notions from other files, for a representation `ρ` of `Γ` on an `O`-module `T`:
* `New.Period.IsAdmissible ρ F`: the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span
  `Bmax ⊗ T` over `Bmax`; `New.Period.nearOne Γ` is the pull-back to `Γ` of the neighbourhoods of
  `1` in `G_p`.
* `New.Period.IsPotentiallyCrystalline ρ`: `ρ` is admissible along `New.Period.nearOne Γ`.
* `New.Period.IsKilledBy ρ s m Q`: `ρ` is potentially crystalline and `Q` evaluated at the linear
  Frobenius `New.Period.linearFrob ρ s m` is zero.
* `New.Period.IsWeilPair s 0`: `s` lies in the inertia group of `G_p`.
* `New.Period.jump ρ γ u`: the multiplicity of the Hodge–Tate jump `u : ℤ` of `ρ` at the
  `ℤ_[p]`-algebra map `γ : O → ℂ_[p]`. It is the dimension over Q̄_p (zero if infinite) of the space
  of `γ`-semilinear maps f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.HasJumps ρ γ J`: for every integer `u`, the multiplicity `jump ρ γ u` equals the
  number of times `u` occurs in the multiset `J`.

## Relation to the literature

Known result: Local Tate duality in degree 1 as an upper bound for orthogonal cocycle groups. Only
an inequality is proved. The bound is proved by Kummer theory and dévissage when `Γ` acts by
elements of `ℓ`-power order. For a general finite module `M`,
`New.DiscreteModule.local_duality_card_dvd` gives only a divisibility, by descent from an open
subgroup `U` of index prime to `#M`. It takes as a hypothesis a largest orthogonal pair of cocycle
groups over `U`, and this file supplies that pair for the reductions of crystalline cocycles
(`h_orth`, `h_max` in `card_pairingAnnihilator_mul_card_dvd`). Perfectness of the duality and the
Euler characteristic formula are outside the scope of this file, and no result in it uses them.
Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic
Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.ArtinSchreierSequence`.
-/

noncomputable section

/-!
## Classes of Galois lattices under duals and tensor products; pairings

The group `Γ` acts on periods through the map `toGp : Γ → G_p` given by `[OverGp Γ p]`. The results
on twisted duals, tensor products and jointly injective maps assume that `O` is a domain, finite
over `ℤ_[p]`.
-/

namespace New.Lift

section

variable {p : ℕ} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

variable {O Γ} [OverGp Γ p]
  (F : Filter Γ) (K : Γ → O[X] → Prop) (U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) (Y L : GalLattice O Γ)

variable {Y L} (P : Pairing Y L)

variable [Free ℤ_[p] O]

/-- The pairing β = `P.extensionForm` of the extension of O by (Y ⊗ L)^∨(1) with Y ⊗ L is
equivariant into the Tate twist: β(gx, gt) = χ(g)·β(x, t) for g in Γ, where `g` acts on the
extension (`extensionRep`) by (λ, o) ↦ (gλ + o·c(g), o), with χ the cyclotomic character. -/
lemma Pairing.extensionForm_equivariant (g : Γ) (x : (Y.tensor L).tateDual × O) (t : Y.tensor L) :
    P.extensionForm (extensionRep
        (LinearMap.toSpanSingleton O (crysCocycles (Y.tensor L).tateDual.ρ) P.cocycle) g x)
        (ρ (Y.tensor L) g t) = χ g • P.extensionForm x t := by
  -- `extensionForm x` is the form `p ^ m • x.1 + x.2 • integralForm`. By `P.pow_smul_cocycle`,
  -- `p ^ m • cocycle g = g integralForm - integralForm`, so `extensionForm` of the action on the
  -- extension is `g` applied to this form, and the dual action twists by `χ g`.
  simp [extensionForm, smul_comm (p ^ _), P.pow_smul_cocycle, -Representation.tprod_apply,
    smul_sub, -nsmul_eq_mul, extensionRep, Units.smul_def, add_assoc]

/-- Let `Y`, `L` be lattices over the `ℤ_[p]`-algebra `O` with an action of the group `Γ`. The
pairing `Y × L → ℤ_p / p ^ m` of `P` is equivariant into the Tate twist: `⟨g y, g l⟩ = χ(g) ⟨y, l⟩`,
with `χ` the cyclotomic character. -/
lemma Pairing.modPairing_rho (g : Γ) (y : Y) (l : L) :
    P.modPairing (Y.ρ g y) (L.ρ g l) = χ g • P.modPairing y l := by
  -- `extensionForm (0, 1) = ψ` and `extensionForm (g (0, 1)) = p ^ m • cocycle g + ψ` for
  -- `ψ = integralForm`. Apply `toZp` to the equivariance of `extensionForm` and reduce modulo
  -- `p ^ m`, which kills the term in `cocycle g`.
  have h_toZp : (P.toZp (P.integralForm (Y.ρ g y ⊗ₜ L.ρ g l)) : QuotSpan (p ^ P.exponent : ℤ_[p])) =
      (χ g • P.toZp (P.integralForm (y ⊗ₜ l)) : ℤ_[p]) := by
    simpa [extensionForm, Selmer.nsmul_quot_eq_zero, -nsmul_eq_mul, extensionRep] using
      congrArg (fun z ↦ (P.toZp z : QuotSpan (p ^ P.exponent : ℤ_[p])))
        (P.extensionForm_equivariant g (0, 1) (y ⊗ₜ l))
  simpa [Pairing.modPairing, Units.smul_def, Algebra.smul_def] using h_toZp

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.ArtinSchreierSequence
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.OC end GRHReadable.New.OC
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OC end GRHReadable.New.Period.OC
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence

`New.Period.OFlat = O^♭` is the tilt of the ring of integers of `ℂ_p`, and `New.Period.CFlat = C^♭`
is its fraction field. We write `New.Period.WittCFlat = W(C^♭)` and `A_inf = W(O^♭)`; the prime is
fixed by `[ThePrime p]`, and `New.Gp p` is the Galois group of `ℚ̄_p` over `ℚ_p`. The ideal
`W(𝔪) = W(𝔪^♭)` of `A_inf` is introduced, and the sets `W(𝔪) + p ^ m W(C^♭)` serve as neighbourhoods
of `0` for which the Galois action on `W(C^♭)` is continuous. For a group Γ (`[GroupOverGp p]`,
elements of type `GroupOverGp.G`) that maps to `Gp p`, and a representation of Γ on a ℤ_p-module T,
the module W(C^♭) ⊗ T with the diagonal action of ℤ × Γ is built, together with base change of
linear and bilinear maps. For T = ℤ_p/p^m(1) this gives an Artin–Schreier sequence: φ − 1 is onto,
and its kernel modulo W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.

## Main definitions and results

* `New.Lift.wittOfMaxIdeal`: the kernel of the reduction `A_inf → W(k)`; by
  `New.Lift.mem_wittOfMaxIdeal` its elements are the Witt vectors none of whose coefficients is a
  unit.
* `New.Lift.WittCFlat.eventually_smul_sub_mem`: for `a`, `d` in `W(C^♭)` and `g` near `1` in
  `New.Gp p`, the element `(g • a - a) * d` lies in `W(𝔪) + p ^ m W(C^♭)`.
* `New.Lift.DiagTensor`: the module W(C^♭) ⊗ T with its diagonal action.
* `New.Lift.smallPart`: the A_inf-submodule W(𝔪^♭)·(1 ⊗ 1) of M = W(C^♭) ⊗ ℤ_p/p^m(1).
* `New.Lift.TateTwist.exists_eq_phi_smul_sub`,
  `New.Lift.TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem` and
  `New.Lift.TateTwist.eq_zero_of_mk_one_mem_smallPart`: φ − 1 is onto M, and its kernel modulo
  W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.
* `New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`: let ρ be a representation with
  ρ(g)y − y divisible by p^m for g near 1, and let L be a linear map from W(C^♭) ⊗ ρ into M. Then
  for each v, L(gv − v) lies in W(𝔪^♭)·(1 ⊗ 1) for g near 1.

Notions from other files:
* `New.Period.toWittResidue`: the ring map `A_inf = W(O^♭) → W(k)`, `k` the residue field of `O^♭`,
  that reduces each Witt coordinate.
* `New.Lift.FrobGroup Γ`: the group `ℤ × Γ`; `FrobGroup.snd` is the projection to `Γ`, `inr g` is
  `(0, g)` and `φ` is `(1, 1)`, which acts as the Frobenius.
* `New.Period.nearOne Γ`: the filter "near `1`" on `Γ`, pulled back from the neighbourhoods of `1`
  in `Gp p`.

## Relation to the literature

Known result: The Artin–Schreier–Witt resolution over the tilt. Only the φ−1 step of Herr's complex
is treated, on Witt vectors of the tilt of C_p modulo p^m, and the Γ-step is not treated. Source: L.
Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.
-/

noncomputable section

/-! ## The ideal W(𝔪^♭) and continuity of the Galois action on W(C^♭) -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra _root_.Ideal.Algebra _root_.algebraMap _root_.Valued _root_.IsLocalRing _root_.IsLocalization _root_.MonoidWithZeroHom.ValueGroup₀ _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.GRHReadable.New.Variety _root_.NeZero _root_.Metric _root_.Perfection _root_.GRHReadable.New.OC _root_.GRHReadable.New.Period.OC _root_.nonZeroDivisors

variable {p : ℕ} [ThePrime p]

/-- An element `σ` of `Gp p` acts on `O^♭` as the map of tilts induced by its action on `O_C`. -/
private lemma smul_oFlat_eq_tiltMap (σ : Gp p) (x : OFlat) :
    σ • x = tiltMap (MulSemiringAction.toRingHom (Gp p) OC σ) x :=
  pow_one _

/-- The `n`-th coordinate of `O^♭ = PreTilt OC p` is multiplicative (stated for `O^♭`, which is the
perfection of `O_C / p` only by definition). -/
private lemma coeff_oFlat_mul (n : ℕ) (a b : OFlat) :
    Perfection.coeff (ModP OC p) p n (a * b) =
      Perfection.coeff (ModP OC p) p n a * Perfection.coeff (ModP OC p) p n b :=
  map_mul (Perfection.coeff (ModP OC p) p n) a b

/-- The `n`-th coordinate of `O^♭` is additive on differences. -/
private lemma coeff_oFlat_sub (n : ℕ) (a b : OFlat) :
    Perfection.coeff (ModP OC p) p n (a - b) =
      Perfection.coeff (ModP OC p) p n a - Perfection.coeff (ModP OC p) p n b :=
  map_sub (Perfection.coeff (ModP OC p) p n) a b

/-- For `h` near `g`, the elements `h • x` and `g • x` of the tilt have the same `n`-th coordinate
modulo `p`: it comes from the translate of `x.untiltRoot n`, whose orbit map is continuous. -/
lemma eventually_coeff_smul_eq (x : OFlat) (g : Gp p) (n : ℕ) :
    ∀ᶠ h : Gp p in nhds g, Perfection.coeff (ModP OC p) p n (h • x) =
      Perfection.coeff (ModP OC p) p n (g • x) := by
  -- `σ` acts on the tilt coordinate by coordinate (`tiltMap`), so the `n`-th coordinate of `σ • x`
  -- is the class modulo `p` of `σ • x.untiltRoot n`.
  have h_coeff_smul (σ : Gp p) : Perfection.coeff (ModP OC p) p n (σ • x) =
      Ideal.Quotient.mk (span {↑p}) (σ • x.untiltRoot n) :=
    (congrArg _ (smul_oFlat_eq_tiltMap σ x)).trans (coeff_tiltMap _ (x.mk_untiltRoot n)).symm
  have h_near : ∀ᶠ h : Gp p in nhds g,
      dist (h • (x.untiltRoot n).val) (g • (x.untiltRoot n).val) < ‖(p : ℂ_[p])‖ :=
    tendsto_nhds.mp (continuousAt_id.smul_const _) _ (by simp [NeZero.ne])
  filter_upwards [h_near] with h h_dist
  -- The two classes agree as the distance is at most `‖p‖`.
  rw [h_coeff_smul, h_coeff_smul, Ideal.Quotient.eq]
  simpa [mem_span_singleton, valRingCp.dvd_iff_norm_le, dist_eq_norm] using h_dist.le

/-- For the valuation topology on `C^♭`, the orbit map `g ↦ g • y` of each `y` is continuous. -/
private lemma continuous_smul_cFlat (y : CFlat) :
    letI : Valued CFlat (ValuationRing.ValueGroup OFlat CFlat) :=
      mk' (ValuationRing.valuation OFlat CFlat)
    Continuous fun g : Gp p ↦ g • y := by
  let h_valued : Valued CFlat (ValuationRing.ValueGroup OFlat CFlat) :=
    mk' (ValuationRing.valuation OFlat CFlat)
  -- It is enough to treat an integral `x`, since every element is a quotient of two such.
  have cont_int (x : OFlat) : Continuous fun g : Gp p ↦ g • (x : CFlat) := by
    refine continuous_iff_continuousAt.mpr fun g s hs ↦ ?_
    -- The type of this ball is left to Lean: written out, it is too slow to elaborate.
    obtain ⟨γ, h_ball⟩ := mem_nhds.mp hs
    -- The radius `γ` is the valuation of a fraction `c / e`; some coordinate of `c` is not zero.
    obtain ⟨⟨c, e⟩, hγ⟩ : ∃ z : OFlat × OFlat⁰,
        restrict₀ (MonoidWithZeroHom.ofClass
          (Valued.v : Valuation CFlat (ValuationRing.ValueGroup OFlat CFlat)))
          (IsLocalization.mk' CFlat z.1 z.2) = γ.val :=
      ((restrict₀_surjective _).comp (mk'_surjective OFlat⁰)) γ.val
    obtain ⟨n, hn⟩ :
        ∃ n : ℕ, Perfection.coeff (ModP OC p) p n c ≠ Perfection.coeff (ModP OC p) p n 0 :=
      not_forall.mp fun h_all ↦ γ.ne_zero <|
        hγ.symm.trans (restrict₀_eq_zero_iff.2 (by simp [show c = 0 from ext h_all]))
    refine (eventually_coeff_smul_eq x g n).mono fun h h_coeff ↦ ?_
    -- Were `h • x` outside the ball, `c / e` would be an integral multiple of `h • x - g • x`,
    -- whose `n`-th coordinate is zero; so that of `c` would be zero too.
    refine h_ball ?_
    rw [← hγ]
    refine v.restrict_lt_iff.mpr (not_le.mp fun ⟨t, ht⟩ ↦ hn ?_)
    have c_eq : t * (h • x - g • x) * e = c := by
      simpa [eq_div_iff, Algebra.smul_def, ← map_mul, ← map_sub] using ht
    rw [← c_eq, coeff_oFlat_mul, coeff_oFlat_mul, coeff_oFlat_sub, h_coeff, sub_self, mul_zero,
      zero_mul, map_zero]
  obtain ⟨⟨c, e⟩, rfl⟩ := mk'_surjective OFlat⁰ y
  have h_div :
      Continuous ((fun g : Gp p ↦ g • (c : CFlat)) / fun g ↦ g • ((e : OFlat) : CFlat)) :=
    (cont_int c).div (cont_int e) fun g ↦ by simp [smul_eq_zero_iff_eq]
  simpa [smul_div₀', Pi.div_def] using h_div

/-- Continuity of the Galois action on `W(C^♭)`: for `a`, `d` in `W(C^♭)` and `m ≥ 0`, for all `g`
near `1` in `Gp p` the element `(g • a - a) * d` lies in `W(𝔪^♭) + p ^ m W(C^♭)`. -/
lemma WittCFlat.eventually_smul_sub_mem (a d : WittCFlat) (m : ℕ) :
    ∀ᶠ g : Gp p in nhds 1, ∃ b ∈ wittOfMaxIdeal, (p : WittCFlat) ^ m ∣ (g • a - a) * d - b := by
  -- The coefficients of `(g • a - a) * d` are continuous in `g` (`continuous_smul_cFlat`) and
  -- vanish at `g = 1`; the first `m` of them lie in the maximal ideal for `g` near `1`, and `b`
  -- is built from these.
  -- Unfold `WittCFlat` to the Witt vectors of `CFlat`, which the rest of the proof uses.
  unfold WittCFlat at *
  let h_valued : Valued CFlat (ValuationRing.ValueGroup OFlat CFlat) :=
    mk' (ValuationRing.valuation OFlat CFlat)
  -- `Z` is `(g • a - a) * d` as a Witt vector of continuous functions of `g`.
  let Z : WittVector p C(Gp p, CFlat) :=
    (mk p (fun i ↦ (⟨fun g ↦ g • a.coeff i, continuous_smul_cFlat _⟩ : C(Gp p, CFlat))) - a) * d
  have eval_Z (g : Gp p) :
      Z.map (ContinuousMap.evalAlgHom ℤ _ g).toRingHom = (g • a - a) * d := by aesop
  have h_coeff (g : Gp p) (i : ℕ) : ((g • a - a) * d).coeff i = Z.coeff i g :=
    congrArg (·.coeff i) (eval_Z g).symm
  -- The maximal ideal is the open unit ball, a neighbourhood of `0`.
  have near_one (i : ℕ) : ∀ᶠ g : Gp p in nhds 1, ∃ c : maximalIdeal OFlat,
      c.val • (1 : CFlat) = Z.coeff i g - Z.coeff i 1 := by
    refine ((Z.coeff i).continuous.tendsto 1).eventually
      (p := fun y ↦ ∃ c : maximalIdeal OFlat, c.val • 1 = y - Z.coeff i 1)
      (mem_nhds.mpr ⟨1, fun y hy ↦ ?_⟩)
    -- An element of valuation less than `1` is the image of some `c` in `O^♭`, and `1` is no
    -- multiple of it in `O^♭`; so `c` is not a unit.
    obtain ⟨⟨c, hc⟩, h_lt⟩ := v.restrict_lt_one_iff.mp hy
    have hc_max : c ∈ maximalIdeal OFlat := by
      intro hu
      have h_inv : hu.unit⁻¹ • c • (1 : CFlat) = 1 := inv_smul_smul hu.unit 1
      rw [hc] at h_inv
      exact h_lt ⟨hu.unit.inv, h_inv⟩
    exact ⟨⟨c, hc_max⟩, hc⟩
  filter_upwards [(Finset.range m).eventually_all.mpr fun i _ ↦ near_one i] with g hg
  choose! c hc using hg
  refine ⟨mk p fun i ↦ c i, mem_wittOfMaxIdeal.mpr fun i ↦ (c i).prop, ?_⟩
  -- Compare the first `m` coefficients: the `i`-th one of `(g • a - a) * d` is `Z.coeff i g`, and
  -- that of the Witt vector of the `c i` is `Z.coeff i g - Z.coeff i 1` (`hc`), with
  -- `Z.coeff i 1 = 0`.
  rw [Witt.pow_dvd_sub_iff_coeff_eq]
  intro i hi
  have h_coeff_one : Z.coeff i 1 = 0 := by simpa using (h_coeff 1 i).symm
  have h_eq : ((g • a - a) * d).coeff i = (c i).val • (1 : CFlat) := by
    rw [h_coeff, hc i (Finset.mem_range.mpr hi), h_coeff_one, sub_zero]
  -- Both sides are now the image of `c i` in `C^♭`.
  simpa [algebraMap_toAlgebra, Algebra.cast, Algebra.smul_def] using h_eq

end New.Lift

/-!
## The module W(C^♭) ⊗ T with its diagonal action

Let ρ be a representation of Γ on a ℤ_p-module T. `New.Lift.DiagTensor` ρ is W(C^♭) ⊗ T over ℤ_p,
with the action of ℤ × Γ (`New.Lift.FrobGroup`) given by m(a ⊗ t) = ma ⊗ ρ(m₂)t, where m₂ is the
image of m in Γ.
-/

section DiagonalTensor

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New _root_.GRHReadable.New.Period

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {ρ ρ' ρ'' : Rep ℤ_[p] Γ} (f : ρ →ₗ[ℤ_[p]] ρ') (b : ρ →ₗ[ℤ_[p]] ρ' →ₗ[ℤ_[p]] ρ'')
  {R R' : Type*} [Semiring R] [Module R WittCFlat] [SMulCommClass ℤ_[p] R WittCFlat] [Semiring R']
  [Module R' WittCFlat] [SMulCommClass ℤ_[p] R' WittCFlat] [SMul R R']
  [IsScalarTower R R' WittCFlat]

namespace New.Lift.DiagTensor

/-- `DiagTensor.induction` with the element last. Stability under addition has a default proof,
meant for the case where `P x` says that additive maps agree at `x`. -/
lemma _root_.GRHReadable.New.Lift.diagTensor_induction {P : DiagTensor ρ → Prop}
    (h : ∀ (a : WittCFlat) (t : ρ), P (mk a t))
    (h_add : ∀ x y : DiagTensor ρ, P x → P y → P (x + y) := by simp +contextual <;> grind)
    (x : DiagTensor ρ) : P x :=
  DiagTensor.induction x h h_add

end New.Lift.DiagTensor

end DiagonalTensor

/-!
## The Artin–Schreier sequence with coefficients ℤ/p^m(1)

Let M be W(C^♭) ⊗ ℤ_p/p^m(1): the module `New.Lift.DiagTensor` of the representation of Γ on ℤ_p/p^m
through the cyclotomic character `New.Period.χ`. In Lean this is
`Rep.of (charRep (QuotSpan (p ^ m)) χ)`, where `QuotSpan` is ℤ_p modulo the span of p^m and
`charRep` makes Γ act through χ.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.Ideal.Quotient _root_.GRHReadable.New.Lift.FrobGroup _root_.algebraMap _root_.WittVector _root_.Witt _root_.GRHReadable.New.Period.Witt

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]

/-- The submodule `New.Lift.smallPart m` is stable under Γ. -/
lemma smul_mem_smallPart {m : ℕ} (g : Γ)
    {x : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))} :
    x ∈ smallPart m → inr g • x ∈ smallPart m := by
  rintro ⟨a, ha, rfl⟩
  -- `g` acts on Witt coordinates by an automorphism, so non-units stay non-units.
  have ga_mem : inr g • a ∈ wittOfMaxIdeal := mem_wittOfMaxIdeal.mpr fun i hi ↦
    mem_wittOfMaxIdeal.mp ha i (.of_map (MulDistribMulAction.toMulEquiv ..) _ hi)
  -- `g` sends `a ⊗ 1` to `g a ⊗ χ g`; move the scalar to the left factor.
  refine ⟨χ g • inr g • a, wittOfMaxIdeal.smul_of_tower_mem _ ga_mem, ?_⟩
  -- `using!`: `smul_tmul` is about `W(C^♭) ⊗ T`, which `DiagTensor` is only by definition; the
  -- plain form leaves `(charRep … χ) g 1` unread as `χ g • 1`.
  simpa [smul_distrib_smul] using! smul_tmul ..

/-- If `φ x - x` lies in `W(𝔪)` modulo `p ^ m`, then `x` is a constant of `ℤ_[p]` modulo `W(𝔪)` and
`p ^ m`. -/
lemma exists_const_of_frobenius_sub {m : ℕ} (x : WittCFlat) {a : Ainf} (ha : a ∈ wittOfMaxIdeal)
    (h_dvd : (p : WittCFlat) ^ m ∣ WittVector.frobenius x - x - algebraMap Ainf WittCFlat a) :
    ∃ c : ℤ_[p], ∃ b ∈ wittOfMaxIdeal,
      (p : WittCFlat) ^ m ∣ x - algebraMap ℤ_[p] WittCFlat c - algebraMap Ainf WittCFlat b := by
  -- `φ - 1` is onto, on `Ainf` and on `WittCFlat`: write `a = φ e - e`, and write `w`, where
  -- `φ x - x - a = p ^ m * w`, as `φ y - y`.
  obtain ⟨w, hw⟩ := h_dvd
  obtain ⟨e, rfl⟩ := a.exists_frobEnd_sub_xi_pow_mul_eq 0
  obtain ⟨y, rfl⟩ := artin_schreier_witt 1 w
  -- The reduction of `e` is fixed by Frobenius, so it is a constant `c`, and `e - c ∈ W(𝔪)`.
  have h_frob_residue : WittVector.frobenius (Period.toWittResidue e) = Period.toWittResidue e := by
    simpa [wittOfMaxIdeal, Period.toWittResidue, frobEnd_eq_frobenius, sub_eq_zero,
      WittVector.ext_iff] using ha
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_frobenius_eq _ h_frob_residue
  -- What is left of `x` is fixed by `φ`, so it is a constant too.
  obtain ⟨c', hc'⟩ : ∃ c' : ℤ_[p], algebraMap ℤ_[p] WittCFlat c' = x - (p ^ m * y + ↑(e - c)) := by
    refine exists_algebraMap_eq_of_frobenius_eq _ ?_
    -- `simp_all` applies `φ` termwise and uses `hw` (how `φ` moves `x`) and that `φ` fixes the
    -- constant `c`; `ring` rearranges.
    simp_all [← phi_smul_wittCFlat, phi_smul_ainf, smul_sub, sub_eq_iff_eq_add]
    ring
  refine ⟨c', e - c, ?_, ?_⟩
  · -- `e - c` reduces to `0`, by the choice of `c`.
    simp [wittOfMaxIdeal, ← hc]
  · simp [hc']

omit Γ in
/-- A constant of `ℤ_[p]` that lies in `W(𝔪)` modulo `p ^ m` is divisible by `p ^ m`. -/
lemma pow_dvd_of_pow_dvd_algebraMap_sub {m : ℕ} (c : ℤ_[p]) {a : Ainf} (ha : a ∈ wittOfMaxIdeal)
    (h_dvd : (p : WittCFlat) ^ m ∣ algebraMap ℤ_[p] WittCFlat c - algebraMap Ainf WittCFlat a) :
    (p : ℤ_[p]) ^ m ∣ c := by
  -- Compare the first `m` Witt coordinates: those of `c` lie in `𝔽_p`, those of `a` are not units.
  change (p : WittVector p CFlat) ^ m ∣
    algebraMap ℤ_[p] (WittVector p CFlat) c - algebraMap Ainf (WittVector p CFlat) a at h_dvd
  rw [← wittVector_map_algebraMap (algebraMap OFlat CFlat), Witt.pow_dvd_sub_iff_coeff_eq] at h_dvd
  rw [← map_dvd_iff (equiv p).symm, map_pow, map_natCast, ← sub_zero ((equiv p).symm _),
    Witt.pow_dvd_sub_iff_coeff_eq]
  -- Now `h_dvd` says that `c` and `a` have the same first `m` coordinates in `CFlat`, and the
  -- goal is that the first `m` coordinates of `c` in `W(𝔽_p)` vanish.
  intro i hi
  have h_coeff : (algebraMap ℤ_[p] Ainf c).coeff i = a.coeff i := (coe_inj ..).mp (h_dvd i hi)
  -- A nonzero element of `𝔽_p` is a unit, so it would make `a.coeff i` a unit.
  suffices h_not_unit : ¬IsUnit (((equiv p).symm c).coeff i) by simpa using h_not_unit
  exact fun hu ↦ mem_wittOfMaxIdeal.mp ha i (h_coeff.subst (hu.map _))

/-- `p ^ m` kills `W(C^♭) ⊗ ℤ_p/p^m(1)`. -/
lemma TateTwist.pow_smul_eq_zero {m : ℕ}
    (d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) : p ^ m • d = 0 := by
  induction d using DiagTensor.induction with
  | h_mk x c => rw [← map_nsmul, Selmer.nsmul_quot_eq_zero dvd_rfl, map_zero]
  | h_add d e hd he => rw [nsmul_add, hd, he, add_zero]

private lemma TateTwist.oneTmul_surjective (m : ℕ) :
    Function.Surjective (TateTwist.oneTmul (Γ := Γ) m) :=
  flip_mk_surjective _ mk_surjective

private lemma TateTwist.oneTmul_sub_oneTmul {m : ℕ} (x y : WittCFlat) :
    TateTwist.oneTmul (Γ := Γ) m x - TateTwist.oneTmul m y = TateTwist.oneTmul m (x - y) :=
  (LinearMap.map_sub₂ ..).symm

/-- The Frobenius `φ` acts on `x ⊗ 1` through its first factor. -/
private lemma TateTwist.phi_smul_oneTmul {m : ℕ} (x : WittCFlat) :
    φ • TateTwist.oneTmul (Γ := Γ) m x = TateTwist.oneTmul m (frobenius x) :=
  (DiagTensor.smul_mk ..).trans (by simp [TateTwist.oneTmul, phi_smul_wittCFlat])

/-- A constant `1 ⊗ c`, for `c` in `ℤ_p`, is `c ⊗ 1`. -/
private lemma TateTwist.mk_one_mk_eq_oneTmul {m : ℕ} (c : ℤ_[p]) :
    .mk 1 (mk (span {(p : ℤ_[p]) ^ m}) c) =
      TateTwist.oneTmul (Γ := Γ) m (algebraMap ℤ_[p] WittCFlat c) :=
  includeRight.commutes c

/-- `x ⊗ 1` lies in `W(𝔪^♭) • (1 ⊗ 1)` exactly when `x` is congruent modulo `p ^ m` to an element
of `W(𝔪^♭)`. -/
private lemma TateTwist.oneTmul_mem_smallPart_iff {m : ℕ} (x : WittCFlat) :
    TateTwist.oneTmul (Γ := Γ) m x ∈ smallPart m ↔
      ∃ a ∈ wittOfMaxIdeal, (p : WittCFlat) ^ m ∣ x - algebraMap Ainf WittCFlat a := by
  -- `y ⊗ 1 = x ⊗ 1` means `x ≡ y` modulo `p ^ m`
  have h_eq (y : WittCFlat) : TateTwist.oneTmul (Γ := Γ) m y = TateTwist.oneTmul m x ↔
      x - y ∈ span {(p : ℤ_[p]) ^ m} • (⊤ : Submodule ℤ_[p] WittCFlat) := by
    have h_quot (z : WittCFlat) : tensorQuotEquivQuotSMul WittCFlat _
        (TateTwist.oneTmul (Γ := Γ) m z) = Submodule.Quotient.mk z :=
      (tensorQuotEquivQuotSMul_tmul_mk ..).trans (by simp)
    rw [← Submodule.Quotient.eq, ← h_quot, ← h_quot, eq_comm]
    exact (LinearEquiv.injective _).eq_iff.symm
  refine exists_congr fun a ↦ and_congr_right' ((h_eq (a • 1)).trans ?_)
  simp [map_span, mem_span_singleton, ← algebraMap_eq_smul_one]

/-- `φ - 1` is onto `W(C^♭) ⊗ ℤ_p/p^m(1)`, as it is onto `W(C^♭)`. -/
lemma TateTwist.exists_eq_phi_smul_sub {m : ℕ}
    (d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :
    ∃ e : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)), d = φ • e - e := by
  obtain ⟨x, rfl⟩ := TateTwist.oneTmul_surjective m d
  obtain ⟨y, rfl⟩ := artin_schreier_witt 1 x
  exact ⟨TateTwist.oneTmul m y, by rw [TateTwist.phi_smul_oneTmul, TateTwist.oneTmul_sub_oneTmul,
    one_mul]⟩

/-- If `φ d - d` lies in `W(𝔪^♭) • (1 ⊗ 1)` (`New.Lift.smallPart`), then `d` is a constant `1 ⊗ k`
modulo that submodule. -/
lemma TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem {m : ℕ}
    {d : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))}
    (hd : φ • d - d ∈ smallPart m) :
    ∃ k : (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ) : Type),
      d - DiagTensor.mk 1 k ∈ smallPart m := by
  obtain ⟨x, rfl⟩ := TateTwist.oneTmul_surjective m d
  rw [TateTwist.phi_smul_oneTmul, oneTmul_sub_oneTmul, oneTmul_mem_smallPart_iff] at hd
  obtain ⟨a, ha, h_dvd⟩ := hd
  -- `x` is a constant `c` modulo `W(𝔪)` and `p ^ m`
  obtain ⟨c, hc⟩ := exists_const_of_frobenius_sub x ha h_dvd
  refine ⟨mk _ c, ?_⟩
  rwa [mk_one_mk_eq_oneTmul, oneTmul_sub_oneTmul, oneTmul_mem_smallPart_iff]

/-- A constant `1 ⊗ k` of `W(C^♭) ⊗ ℤ_p/p^m(1)` lies in `W(𝔪^♭) • (1 ⊗ 1)` (`New.Lift.smallPart`)
only for `k = 0`. -/
lemma TateTwist.eq_zero_of_mk_one_mem_smallPart {m : ℕ}
    {k : (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ) : Type)}
    (hk : DiagTensor.mk 1 k ∈ smallPart m) : k = 0 := by
  -- `k` is the class of some `c : ℤ_[p]`
  obtain ⟨c, rfl⟩ := mk_surjective k
  rw [TateTwist.mk_one_mk_eq_oneTmul, TateTwist.oneTmul_mem_smallPart_iff] at hk
  obtain ⟨a, ha, h_dvd⟩ := hk
  exact (eq_zero_iff_dvd ..).2 (pow_dvd_of_pow_dvd_algebraMap_sub c ha h_dvd)

/-- Let `ρ` be a representation of `Γ` with `g y - y` divisible by `p ^ m` for `g` near `1`, for
each `y`, and `L` a `W(C^♭)`-linear map from `W(C^♭) ⊗ ρ` to `W(C^♭) ⊗ ℤ_p/p^m(1)`. Then for each
`v`, `L (g v - v)` lies in `W(𝔪^♭) • (1 ⊗ 1)` (`New.Lift.smallPart`) for `g` near `1`. -/
lemma TateTwist.eventually_map_smul_sub_mem_smallPart {m : ℕ} {ρ : Rep ℤ_[p] Γ}
    (h_near : ∀ y : ρ, ∀ᶠ g : GroupOverGp.G in nearOne Γ, ∃ w : ρ, ρ.ρ g y - y = p ^ m • w)
    (L : DiagTensor ρ →ₗ[WittCFlat] DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ)))
    (v : DiagTensor ρ) :
    ∀ᶠ g : GroupOverGp.G in nearOne Γ, L (inr g • v - v) ∈ smallPart m := by
  induction v using DiagTensor.induction with
  | h_mk x y =>
    -- Write `L (1 ⊗ y) = d ⊗ 1`. Near `1`, `g` fixes `y` modulo `p ^ m`, and `(g x - x) * d` lies
    -- in `W(𝔪)` modulo `p ^ m` (`WittCFlat.eventually_smul_sub_mem`).
    obtain ⟨d, hd⟩ := TateTwist.oneTmul_surjective m (L (.mk 1 y))
    have h_map (a : WittCFlat) : L (.mk a y) = TateTwist.oneTmul m (a * d) := by
      trans a • L (.mk 1 y)
      · simp [← map_smul, ← DiagTensor.mk.map_smul₂]
      · simp [← hd, TateTwist.oneTmul, ← DiagTensor.mk.map_smul₂]
    filter_upwards [(WittCFlat.eventually_smul_sub_mem x d m).comap _, h_near y] with g hg ⟨w, hw⟩
    have h_map_sub : L (inr g • .mk x y - .mk x y) = TateTwist.oneTmul m ((inr g • x - x) * d) := by
      simp [eq_add_of_sub_eq hw, TateTwist.pow_smul_eq_zero, h_map, TateTwist.oneTmul_sub_oneTmul,
        sub_mul]
    rwa [h_map_sub, TateTwist.oneTmul_mem_smallPart_iff]
  | h_add v w hv hw =>
    filter_upwards [hv, hw] with g hv_mem hw_mem
    simpa [add_sub_add_comm] using add_mem hv_mem hw_mem

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartDeRham
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+, the closure of S[E/p] with p inverted.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift.FrobGroup _root_.ValuationRing _root_.NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

variable {a : ℕ} {b : ℕ} (g : k.galMonoid)

/-- For any action of ℤ × Γ on a type X, an element g of the Galois monoid of the chart commutes
with φ^a. -/
lemma smul_phi_pow_comm {X : Type*} [MulAction (FrobGroup Γ) X] (x : X) :
    g • φ ^ a • x = φ ^ a • g • x := by
  -- the second component of `φ` is `1`, and the first factor `ℤ` is commutative
  have h_comm : Commute (g : FrobGroup Γ) (φ ^ a) :=
    (Commute.prod (.all _ _) (.one_right _)).pow_right a
  simp only [Submonoid.smul_def, smul_smul, h_comm.eq]

lemma zTau_dvd_phi_pow_smul (a : ℕ) : k.zTau ∣ φ ^ a • k.zTau := by
  simp [k.z_eq_teichmuller, phi_pow_smul, mul_dvd_mul, tau, sub_one_dvd_pow_sub_one, zTau,
    NeZero.ne]

lemma not_frobE_dvd_zTau (a : ℕ) : ¬(k.frobE a : Ainf) ∣ k.zTau := by
  -- `zTau` divides `φ ^ a • zTau`, and `φ ^ a • E` does not divide the latter.
  intro h
  simpa [zTau, frobE_dvd_iff, Chart.theta_z_ne_zero] using h.trans (zTau_dvd_phi_pow_smul a)

/-! ### The action of Γ' on the chart -/

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.IntermediateField _root_.IntermediateField.algebraAdjoinAdjoin _root_.GRHReadable.New.Period.BdRPlus _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

variable {a}

namespace KummerChart

variable (g : k.galMonoid)

/-- An element g of the Galois monoid commutes with the map `r ↦ φ^{-a} r` from A_inf to
BdR. -/
@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r = phiInvToBdR a (g • r) := by
  simp [phiInvToBdR, eq_inv_smul_iff, ← smul_phi_pow_comm]

end KummerChart

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Modules
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms

For a Kummer chart `k : New.Lift.KummerChart Γ` there is a ring S ⊂ A_inf, the image of Λ⟦X⟧ with
Λ = W(𝔽_{p^f}), and a subgroup Γ' of Γ. Kisin modules are defined inside `L.Ambient = W(C^♭) ⊗ L`
for a lattice L with prescribed jump sets. The objects are functorial in L and compatible with
Frobenius and with Γ'. They split according to the letters `i ∈ 𝔽_{p^f}ˣ`, on which the root of
unity ζ of the coefficients acts as the Teichmüller lift `ω i = letterTeich i`.

## Main definitions and results

* `New.Lift.KummerChart.Letter`: the letters, the units i of 𝔽_{p^f}. For coefficients O with
  ζ^(p^f − 1) = 1 (`New.Lift.KummerChart.Coeffs`), the letter i cuts out the part
  `New.Lift.KummerChart.JumpLattice.letterPart` where ζ = [i].
* `New.Lift.KummerChart.JumpLattice`: a lattice L, crystalline over Γ', with a finite set
  `jumpSet i` of integers for each letter that holds its jumps at the embeddings above i.
* `New.Lift.KummerChart.JumpLattice.forms`: forms, A_inf-linear maps to B_dR that are Γ'-equivariant
  on 1 ⊗ L.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`, `New.Lift.KummerChart.JumpLattice.kisinModule`,
  `New.Lift.KummerChart.JumpLattice.kisinLoc`: an A_inf-module cut out by forms, the Kisin module N,
  and N with all φ^a E inverted.
* `New.Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj`,
  `New.Lift.KummerChart.JumpLattice.sum_letterProj`: `e i = letterProj i` projects onto the letter
  `i`, and the `e i` sum to the identity.
* `New.Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred`: the functionals of type `u`
  at `i`, modulo those of type `u - 1`, are spanned over Q̄_p by at most `L.jumpMultiplicity i u` of
  them.
* `New.Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem`: if `n ∉ L.jumpSet i`, the
  functionals of type `n` at `i` are of type `n - 1`.

Notions from other files:
* `New.Lift.KummerChart`: a chart Λ⟦X⟧ → A_inf (ring `S`, element `E` generating ker θ,
  `frobE a` = φ^a(E)) together with a subgroup Γ' of Γ whose fixed field it belongs to.
* `New.Lift.GalLattice`: a finite free O-module with an O-linear representation of Γ.
* `New.Period.WittCFlat`: the ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of
  the tilt O^♭ of the ring of integers of C_p.
* `New.Period.overZp`: a representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.jump`: the multiplicity of a Hodge–Tate jump u of a representation at an embedding γ
  of the coefficients into ℂ_p.

## Relation to the literature

Known result: Hodge–Tate weights of Kisin modules. This is the analogue, for the Kisin module of one
Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves
only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds
per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of
each jump.
Source: L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498,
§III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996),
375–400.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

/-!
## Letters, lattices with jump sets, forms and Kisin modules

* `New.Lift.saturateBy`: the saturation of a submodule P by a submonoid M, the x with mx in P for
  some m in M.
* `New.Lift.KummerChart.Letter`, `New.Lift.KummerChart.Coeffs`,
  `New.Lift.KummerChart.JumpLattice`: the letters, rings of coefficients with a root ζ, and
  lattices with jump sets.
* `New.Lift.KummerChart.JumpLattice.letterOp`, `letterPart`, `letterProj`: the operator ω(i)⁻¹ζ,
  the part at the letter i, and the projector onto it.

Conventions: `New.Lift.FrobGroup Γ` = ℤ × Γ acts on W(C^♭) ⊗ L, with φ the Frobenius;
`DiagTensor.mk 1 t` is 1 ⊗ t; `hodgeFil n` is tⁿB_dR^+; E is an element of S, a generator of ker θ,
and `k.frobE a` is φ^a E.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.Fintype _root_.Algebra

/-! ### Saturation of a submodule -/

namespace KummerChart

/-! ### Letters, coefficients and lattices with jump sets -/

end KummerChart

end New.Lift

/-!
## Letter projectors, functoriality, and forms of a given type

A functional is an `A_inf`-linear map `L.Ambient → B_dR`. It is invariant (`forms`) if it is
`Γ'`-equivariant on `1 ⊗ L`. It is of type `u` at `i` (`formsOfType`) if moreover it maps
`letterProj i (1 ⊗ L)` into `t ^ (-u) B_dR⁺`.
-/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L L' : JumpLattice O} {l a b : ℕ} {i i' : Letter} {n : ℤ}
  {x : L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : FrobGroup Γ) {μ : L.Functional}

/-! ### The projectors to the letters -/

/-- x lies in the part at the letter i exactly when ζ acts on it as the Teichmüller lift ω(i). -/
lemma mem_letterPart_iff_mulZeta :
    x ∈ letterPart i ↔ L.mulZeta.wittMap x = k.letterTeich i • x :=
  sub_eq_zero.trans (inv_smul_eq_iff (g := k.letterTeich.toHomUnits i))

/-- If `m` in ℤ × Γ sends ω(i)⁻¹ to ω(i')⁻¹, it carries the projector to the letter i into the
projector to the letter i'. -/
lemma smul_letterProj {m : FrobGroup Γ}
    (h_teich : m • (k.letterTeich i⁻¹).val = k.letterTeich i'⁻¹) (x : L.Ambient) :
    m • L.letterProj i x = L.letterProj i' (m • x) := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [letterProj, smul_comm m, smul_sum, smul_eq_val_smul, h_teich,
    frobGroup_smul_smul]
  | h_add x y hx hy => simp [hx, hy]

/-- An element `g` of the Galois monoid of the chart commutes with the projector to each letter. -/
lemma gal_smul_letterProj (x : L.Ambient) :
    g.val • L.letterProj i x = L.letterProj i (g.val • x) := by
  -- `g` comes from `Γ'`, which fixes the Teichmüller lift `letterTeich i⁻¹`
  obtain ⟨γ, hγ⟩ := g.property
  refine smul_letterProj ?_ x
  rw [← hγ]
  exact (fixes γ).1 _

/-- φ^l sends ω(i)⁻¹ to ω(j)⁻¹, where j is the image of i under the l-th power of i ↦ i^p. -/
lemma phi_pow_smul_letterTeich :
    φ ^ l • (k.letterTeich i⁻¹).val = k.letterTeich ((k.letterFrob ^ l) i)⁻¹ := by
  -- `φ ^ l` raises the Teichmüller lift `letterTeich i⁻¹` to the power `p ^ l`, as `letterFrob ^ l`
  -- does with `i`. We use `erw`, as `frobEnd` is `x ↦ x ^ p` only up to unfolding.
  erw [phi_pow_smul, k.letterFrob.coe_pow, pow_iterate, map_pow, k.S.coe_pow, Subtype.coe_mk,
    map_teichmuller]
  simp

/-- The projector to the letter i takes values in the part at the letter i. -/
lemma letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i := by
  -- Let `q` be the order of `k.Letter`. The geometric sum gives
  -- `(letterOp i - 1) * ∑ n < q, letterOp i ^ n = letterOp i ^ q - 1`, and `letterOp i ^ q = 1`
  -- because `ζ ^ q = 1` and `i⁻¹ ^ q = 1`.
  have hζ : O.ζ.val ^ Fintype.card k.Letter = 1 := by simpa using O.ζ.property
  have h_order (y : L.Ambient) : (L.letterOp i ^ Fintype.card k.Letter) y = y := by
    induction y using DiagTensor.induction with
    | h_mk a t => simp [← map_pow, hζ, map_one]
    | h_add y z hy hz => rw [map_add, hy, hz]
  change ((L.letterOp i - 1) * L.letterProj i) x = 0
  simp [letterProj, mul_geom_sum, h_order]

/-- x lies in the part at the letter i exactly when the projector to i fixes it. -/
lemma mem_letterPart_iff_letterProj : x ∈ letterPart i ↔ L.letterProj i x = x := by
  constructor
  · -- if `letterOp i` fixes `x`, so do its powers, and `letterProj i` is their average
    intro hx
    simp_all [letterProj, End.pow_apply, letterPart, Function.iterate_fixed, sub_eq_zero,
      invOf_smul_eq_iff, Nat.cast_smul_eq_nsmul]
  · intro h_fixed
    simpa [h_fixed] using (letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i)

/-- The part at each letter is stable under the Galois monoid of the chart, in both directions. -/
lemma gal_smul_mem_letterPart : g • x ∈ letterPart i ↔ x ∈ letterPart i := by
  simp [mem_letterPart_iff_letterProj, k.galMonoid.smul_def, ← gal_smul_letterProj,
    smul_left_cancel_iff]

/-- `φ ^ a • x` lies in the part at the letter i exactly when x lies in the part at `i.stepBack a`,
the letter whose `p ^ a`-th power is i. -/
lemma phi_pow_smul_mem_letterPart_iff :
    φ ^ a • x ∈ letterPart i ↔ x ∈ letterPart (i.stepBack a) := by
  have h_comm (y : L.Ambient) :
      φ ^ a • L.letterProj (i.stepBack a) y = L.letterProj i (φ ^ a • y) := by
    simpa using smul_letterProj (phi_pow_smul_letterTeich (l := a) (i := i.stepBack a)) y
  simp [mem_letterPart_iff_letterProj, ← h_comm, smul_left_cancel_iff]

/-! ### Small facts on the Kisin module and the constants -/

/-! ### Invariant functionals and their conjugates -/

/-! ### The letters decompose the module -/

/-- The projectors to the letters sum to the identity of W(C^♭) ⊗ L. -/
lemma sum_letterProj (x : L.Ambient) : ∑ i : Letter, L.letterProj i x = x := by
  -- Orthogonality of characters of the cyclic group `k.Letter`, of order `q` say: for `0 < n < q`
  -- the character `i ↦ letterTeich i⁻¹ ^ n` is not trivial, so its values sum to zero.
  have h_orth (n : ℕ) (hn : n ∈ Finset.range (Fintype.card k.Letter)) (hn₀ : n ≠ 0) :
      ∑ i, k.letterTeich i⁻¹ ^ n = 0 := by
    refine sum_hom_units_eq_zero (k.letterTeich.comp invMonoidHom ^ n) fun h_triv ↦ ?_
    have hn_lt : n < Nat.card k.Letter := by simpa using hn
    obtain ⟨i, hi⟩ : ∃ i : k.Letter, i ^ n ≠ 1 := exists_pow_ne_one_of_isCyclic hn₀ hn_lt
    -- The zeroth Witt component of `letterTeich i ^ n = 1` gives `i ^ n = 1`.
    have h_coeff : Units.val (i ^ n : (flatFq k.f)ˣ) = ((1 : (flatFq k.f)ˣ) : flatFq k.f) := by
      -- Elaborator: `using!`; the Teichmüller coefficient is matched only after unfolding.
      simpa [letterTeich, algebraMap_toAlgebra, ← map_pow] using!
        congrArg (fun s : k.S ↦ s.val.coeff 0) (DFunLike.congr_fun h_triv i⁻¹)
    exact hi (Units.ext h_coeff)
  suffices ∑ i : k.Letter, ∑ n ∈ Finset.range (Fintype.card k.Letter),
      k.letterTeich i⁻¹ ^ n • (L.mulZeta.wittMap ^ n) x =
    Fintype.card k.Letter • x by
      simpa [letterProj, letterOp, ← smul_sum, smul_pow, invOf_smul_eq_iff, Nat.cast_smul_eq_nsmul]
  -- After exchanging the two sums only the term `n = 0` survives, and it equals `q • x`.
  rw [sum_comm, sum_eq_single 0 (fun n hn hn₀ ↦ ?_) (by simp)]
  · simp
  · -- Elaborator: `erw`, as the scalar `0` of `S` acts here through A_inf only up to unfolding.
    erw [← sum_smul, h_orth n hn hn₀, zero_smul]

/-! ### Functionals of given type and Hodge–Tate jumps -/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.ExponentLattices
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattices with prescribed orders, depth steps and the depth lemma

This file studies lattices with prescribed orders in W(C^♭) ⊗ L, for a lattice datum L over a
Kummer chart k with ring S = Λ⟦z⟧ ⊆ A_inf, coordinate z, p_a = φ^a(E), δ = zτ and Galois group Γ'.
Here τ = `tau` is the element [ε^{1/p}] − 1 of A_inf, `valueAt a μ` is μ ∘ φ^{−a} with values in
B_dR, and `hodgeFil n` is tⁿB_dR^+. `L.withOrders i c` consists of the x in the A_inf-span
`L.kisinLocAinf` at the letter i with `valueAt a μ x ∈ hodgeFil (c a u)` for all a, all u in
`L.jumpSet (i.stepBack a)` and all forms μ of type u at the letter `i.stepBack a`; such x are said
to have orders c at i. An element x of the Kisin module `L.kisinLoc` (all φ^a E inverted) has
depth n at p_a for a form μ if `valueAt a μ x` is a constant modulo `hodgeFil n`. Such an x at the
letter i has depth o a u at p_a for all a, all u in `L.jumpSet (i.stepBack a)` and all forms of
type u at `i.stepBack a` if and only if gx − x has orders o at i for every g in Γ'
(`New.Lift.KummerChart.JumpLattice.mem_invariantsMod_withOrders_iff`). The depth lemma gives an
operator p^c + υ ∑ (t_l − 1)/δ, with t_l in Γ', that sends elements of depth n to elements whose
value is a constant modulo `hodgeFil (n + 1)`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.withOrders`: the elements with orders at least c(a, u) at p_a
  on the jumps u.
* `New.Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le`: the gap rule, bounds for forms
  whose type need not be a jump.
* `New.Lift.KummerChart.JumpLattice.invariantsMod`: the x with gx − x in Q for all g in Γ'.
* `New.Lift.KummerChart.JumpLattice.mem_withOrders_improvedOrders`: an element with orders lo
  that is invariant modulo the elements with orders hi has the orders
  `New.Lift.KummerChart.JumpLattice.improvedOrders lo hi`.
* `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ`: the depth lemma, with c =
  `k.cost a n`.

Notions from other files:
* `New.Lift.KummerChart.galMonoid`: the group Γ' as a submonoid of `FrobGroup Γ` = ℤ × Γ, whose
  first factor is generated by the Frobenius `φ`.
* `New.Lift.thetaPhiInv`: the ring map θ ∘ φ^{−a} from A_inf to O_C, with kernel generated by p_a.
* `New.Lift.KummerChart.JumpLattice.kisinLocAinf`, `New.Lift.KummerChart.JumpLattice.kisinLoc`: the
  A_inf-module A_inf·𝒩 and the S-module 𝒩 in `L.Ambient` = W(C^♭) ⊗ L, where 𝒩 is the Kisin module
  with all p_a inverted (`New.Lift.KummerChart.JumpLattice.span_kisinLoc` shows that the first,
  defined as a saturation, is the span of the second).
* `New.Lift.KummerChart.JumpLattice.formsOfType`: the A_inf-linear maps `L.Ambient → B_dR` that are
  Γ'-equivariant on 1 ⊗ L and send its projection to the letter i into t^{−u}B_dR^+.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` generated over
  `localFieldOf k.subgroup` by the images of `S_B = k.bicommutant ⊆ B⁺` and of `φ^{-a} S`.
* `New.Lift.KummerChart.Letter`: the units of the field with p^f elements. The letter `i.stepBack a`
  is the one whose p^a-th power is i, `L.letterPart i` is the part of `L.Ambient` on which the root
  of unity ζ of the coefficient ring acts as the Teichmüller lift of i, and `L.jumpSet i` is a
  finite set of integers, called the jumps at i, that contains the Hodge–Tate jumps of L above i.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work. See
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.MulAction _root_.Pointwise _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.NeZero _root_.MulSemiringAction _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra _root_.LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

/-! ### Steps in the Galois group of the chart and their costs -/

namespace JumpLattice

/-! ### Lattices with given orders -/

variable {a i c} {L' : JumpLattice O} {c' : ℕ → ℤ → ℤ} {μ : L.Functional} {x : L.Ambient}
  {g : k.galMonoid}

/-- `x` has orders `c` at the letter `i` if and only if it lies in `L.kisinLocAinf` and in the
part at `i`, and `L.valueAt a μ x` lies in `hodgeFil (c a u)` for all `a`, all jumps `u` at the
letter `i.stepBack a` and all forms `μ` of type `u` at that letter. -/
lemma mem_withOrders_iff :
    x ∈ L.withOrders i c ↔
      x ∈ L.kisinLocAinf ∧ x ∈ L.letterPart i ∧ ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a),
        ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c a u) :=
  and_assoc

/-- To raise orders it is enough to check the values where they go up. Let L be a lattice with
Galois action over the Kummer chart, and let i be a letter. Let x in `L.Ambient` = W(C^♭) ⊗ L have
orders c at i. This means three things. First, x lies in `L.kisinLocAinf`, the A_inf-span of the
Kisin module with all φ^a E inverted. Second, x lies in the part at i. Third,
`valueAt a μ x` = μ(φ^{−a}x) lies in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
j = `i.stepBack a` and all forms μ of type u at j. Suppose μ(φ^{−a}x) lies in t^{c'(a,u)}B_dR^+ for
all such a, u and μ with c(a, u) < c'(a, u). Then x has orders c' at i. -/
lemma mem_withOrders_of_mem_hodgeFil {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_raise : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c a u < c' a u →
      ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c' a u)) :
    x ∈ L.withOrders i c' := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨h_span, h_letter, fun a u hu μ hμ ↦ ?_⟩
  obtain h_lt | h_ge := lt_or_ge (c a u) (c' a u)
  exacts [h_raise a u hu h_lt μ hμ, hodgeFil_anti h_ge (h_exp a u hu μ hμ)]

/-- Saturation: let r in A_inf be divisible by no φ^a E, and let x lie in `L.kisinLocAinf`, the
A_inf-span of the Kisin module with all φ^a E inverted. If rx has orders c at the letter i, then
so does x. -/
lemma mem_withOrders_of_smul {r : Ainf} (hr : ∀ a : ℕ, ¬(k.frobE a).val ∣ r)
    (hx : x ∈ L.kisinLocAinf) (hrx : r • x ∈ L.withOrders i c) :
    x ∈ L.withOrders i c := by
  obtain ⟨-, h_letter, h_exp⟩ := mem_withOrders_iff.1 hrx
  refine mem_withOrders_iff.2 ⟨hx, ?_, fun a u hu μ hμ ↦ ?_⟩
  · simpa [mem_letterPart_iff_letterProj, show r ≠ 0 from fun h ↦ hr 0 (by simp [h])]
      using h_letter
  · have h_mul : phiInvToBdR a r * L.valueAt a μ x ∈ hodgeFil (c a u) := by
      simpa using h_exp a u hu μ hμ
    rwa [← mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr a) 1, zpow_one]

/-! ### Divisibility of `g x - x` by `zTau` -/


/-! ### Frobenius, values and retractions -/

/-- The map `E ^ h • φ` preserves the Kisin module `L.kisinModule`. Here `h = L.jumpBound` is the
least natural number with all Hodge–Tate jumps of `L` over `Γ'` in `[-h, h]`, and `k.frobEUnit 0` is
`E` as a unit of `W(C^♭)`. This is a part of `frame_theorem`. -/
lemma frobEUnit_pow_smul_phi_smul_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule :=
  L.frame_theorem.frobEUnit_pow_smul_phi_smul_mem_kisinModule x hx

/-- Frobenius φ maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted, into itself. -/
lemma phi_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ • x ∈ L.kisinLoc := by
  refine kisinLoc_induction (C := fun y ↦ φ • y ∈ L.kisinLoc) hx (fun y hy ↦ ?_) fun a y _ ih ↦ ?_
  · rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := 0) (n := L.jumpBound), zpow_natCast]
    exact kisinModule_le_kisinLoc (frobEUnit_pow_smul_phi_smul_mem_kisinModule hy)
  · -- `φ (p_a • y) = p_(a+1) • φ y`, and `p_(a+1)` can be cancelled
    rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := a + 1) (n := 1)]
    simpa [val_frobE, pow_succ', mul_smul, frobGroup_smul_smul] using ih

/-- Every power φ^l of Frobenius maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted,
into itself. -/
lemma phi_pow_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ ^ l • x ∈ L.kisinLoc := by
  induction l with
  | zero => simpa using hx
  | succ l ih => simpa only [pow_succ', mul_smul] using phi_smul_mem_kisinLoc ih

/-! ### The gap rule and depth -/

/-- Let x lie in the Kisin module `L.kisinLoc` (all φ^a E inverted) and g in the Galois group Γ' of
the chart. If gx − x has orders c at the letter i (`L.withOrders i c`), then so does
(gx − x)/(zτ). -/
lemma zTauUnit_inv_smul_sub_mem_withOrders {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLoc) (h_orders : g • x - x ∈ L.withOrders i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.withOrders i c := by
  refine mem_withOrders_of_smul not_frobE_dvd_zTau (zTauUnit_inv_smul_sub_mem_kisinLocAinf g hx)
    ?_
  rwa [← zTauUnit_smul, smul_inv_smul]

end JumpLattice

end New.Lift.KummerChart

end ExponentLattices

/-! ## Invariants modulo a submodule and the depth lemma -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.HodgeExpansion
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponents of lattice elements in a Hodge basis and the length of one step on a line

Let `L` be a crystalline lattice over a Kummer chart `k` with prime `p` and residue degree
`f = k.f`. A letter is a unit of the field with `p ^ f` elements; it singles out some of the
embeddings of the coefficients into `ℂ_p`, and `i.stepBack a` is the letter `j` with `j^(p^a) = i`.
Take an element `x` of `L.kisinLocAinf` lying in the letter `i`. Then `x ∈ L.withOrders i c` says
the following: for every level `a : ℕ` and every form `μ` of a type `u ∈ L.jumpSet j` at the letter
`j = i.stepBack a`, the value `valueAt a μ x = μ (φ^(-a) x)` lies in `t^(c a u) B_dR⁺`. The file
shows how exponents behave under coordinates and Frobenius. It then shows that among sufficiently
many elements with given exponents some primitive `ℤ_[p]`-combination gains a step: it splits into
parts with raised exponents. The line `u` of a system `c` of exponents is the family `a ↦ c a u`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`: the standard exponents
  `New.Lift.KummerChart.stdOrders l` cut out, at the letter, the span
  `New.Lift.KummerChart.JumpLattice.frobKisinAinf l`, the image of `L.kisinAinf` under `φ^l`.
  On the line `u` these exponents are `0` below level `l` and `-u` from level `l` on.
* `New.Lift.KummerChart.JumpLattice.prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff`:
  for a product `F` of integer powers of the `φ^a(E)`, the module `F` times the `S`-span of the
  image under `φ^l` of the Kisin module `L.kisinModule` is cut out in `L.kisinLoc`, at the letter,
  by the standard exponents raised by those of `F`.
* `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders`: exponents add under an
  equivariant bilinear map of lattices.
* `New.Lift.KummerChart.JumpLattice.raiseOrder`, `New.Lift.KummerChart.JumpLattice.raiseOrdersAt`:
  the system of exponents `o` with the single value `o a u`, or all values at the level `a`, raised
  by one.
* `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup`: let the chart be
  unramified and the jump `u` of multiplicity at most `n` at the letter `b` steps before `l`. Let
  `o b u < o b v` on the lines `v < u` in `L.jumpSet (l.stepBack b)`. Then any `k.f * n + 1`
  elements of `L.kisinLoc` with exponents `o` at the letter `l` have a `ℤ_[p]`-combination with one
  coefficient `1` that is the sum of two elements of `L.kisinLoc`: one with all exponents at level
  `0` raised by one, and one with the exponent at level `b` on the line `u` raised by one.

Notions from other files:
* `JumpLattice O`: a finite free `O`-module `L` with a crystalline action and, for each letter `i`,
  a finite set `L.jumpSet i` that holds its jumps. `L.Ambient` is `W(C^♭) ⊗ L`, and `L.Functional`
  is the type of `A_inf`-linear maps `L.Ambient → B_dR`.
* `L.forms`, `L.formsOfType i u`: the functionals that are `Γ'`-equivariant on `1 ⊗ L`, and those
  among them that send the letter-`i` projection of `1 ⊗ L` into `t^(-u) B_dR⁺`.
* `L.ainfLattice` is the `A_inf`-span of `1 ⊗ L`. `L.kisinAinf` consists of the `x` in
  `A_inf[1/τ] ⊗ L` with `μ (φ^n x) ∈ B_dR⁺` for all forms `μ` and all `n ≥ 1`, and
  `L.kisinLocAinf` is its saturation by the elements `k.frobE a = φ^a(E)`.
* `saturateBy M P`: the elements that some member of the submonoid `M` multiplies into `P`.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` and `New.Congruences.Lifting.CupOrthogonalityBounds` for
related work. For sources see `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

/-! ## Standard exponents, Frobenius on exponents, and additivity of exponents -/

section HodgeExpansion

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}
  {L A C : JumpLattice O}

section StandardExponents

variable {l a : ℕ} {i : k.Letter} {n : ℤ} {μ : L.Functional} {c : ℕ → ℤ → ℤ}
  {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}

/-- Let `μ` be a form. Let `x` lie in `L.kisinLocAinf`, that is, a product of elements `φ^j(E)`
multiplies it into `L.kisinAinf`, the module of the `z` in `A_inf[1/τ] ⊗ L` with `ν (φ^j z) ∈ B_dR⁺`
for all forms `ν` and all `j ≥ 1`. Then `μ (φ ^ (m + 1) • x)` lies in `hodgeFil 0 = B_dR⁺`. -/
lemma apply_phi_pow_succ_smul_mem_hodgeFil_zero (hμ : μ ∈ L.forms) (hx : x ∈ L.kisinLocAinf)
    (m : ℕ) : μ (φ ^ (m + 1) • x) ∈ hodgeFil 0 := by
  -- True on `L.kisinAinf` by definition; it remains to cancel a factor `k.frobE j`.
  refine saturateBy_induction hx (fun y ⟨_, hy_int⟩ ↦ hy_int m μ hμ) fun j y hy ↦ ?_
  -- Frobenius turns the factor into `k.frobE (m + 1 + j)`, which `k.frobE 0` does not divide.
  have h_not_dvd : ¬(k.frobE 0 : Ainf) ∣ k.frobE (m + 1 + j) := not_frobE_dvd_frobE_of_ne (by lia)
  have h_factor : φ ^ (m + 1) • (k.frobE j).val • y =
      (k.frobE (m + 1 + j)).val • φ ^ (m + 1) • y := by
    simp [val_frobE, pow_add, mul_smul, frobGroup_smul_smul]
  have h_mul : phiInvToBdR 0 (k.frobE (m + 1 + j)).val * μ (φ ^ (m + 1) • y) ∈ hodgeFil 0 := by
    rwa [h_factor, ← valueAt_zero, map_smulₛₗ, valueAt_zero] at hy
  exact (mul_mem_hodgeFil_iff_of_not_frobE_dvd h_not_dvd 1).1 (by rwa [zpow_one])

/-- Frobenius shifts exponents. If `x` has exponents `c` at `i.stepBack l`, then `φ ^ l • x` has the
following exponents at `i`: `0` at levels `a < l`, and `c (a - l)` at levels `a ≥ l`. -/
lemma phi_pow_smul_mem_withOrders (hx : x ∈ L.withOrders (i.stepBack l) c) :
    φ ^ l • x ∈ L.withOrders i (shiftedOrders l 0 c) := by
  obtain ⟨⟨hx_loc, hx_letter⟩, hx_value⟩ := hx
  refine ⟨⟨span_kisinLoc.le <| mapsTo_span (f := semilinearAct (φ ^ l))
    (fun _ ↦ phi_pow_smul_mem_kisinLoc) (span_kisinLoc.ge hx_loc),
    phi_pow_smul_mem_letterPart_iff.2 hx_letter⟩, fun a u hu μ hμ ↦ ?_⟩
  -- The value of φ^l x at level a is μ(φ^{l-a} x).
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, l = a + m + 1 ∨ a = l + m := ⟨max (l - a - 1) (a - l), by lia⟩
  · -- The value is μ(φ^{m+1} x), and the exponent is 0.
    simpa [valueAt, pow_add, mul_smul, Nat.lt_succ_iff] using
      apply_phi_pow_succ_smul_mem_hodgeFil_zero hμ.1 hx_loc m
  · -- The value is that of x at level m.
    rw [show i.stepBack (l + m) = (i.stepBack l).stepBack m by simp [pow_add]] at hu hμ
    simpa [valueAt, pow_add, mul_smul] using hx_value m u hu μ hμ

/-! ### The standard exponents -/

end StandardExponents

/-! ### Exponents add -/

end HodgeExpansion

/-!
## The length of one step on one line of exponents

`New.Lift.KummerChart.JumpLattice.withOrders l o` is the module of elements at the letter `l`
with exponent at least `o a v` at every level `a` on every line `v`.
-/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupProductBound
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart end GRHReadable.New.Lift.KummerChart
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sides of a pairing, cokernel killers and the pairing lemma for cup products

A side `New.Lift.KummerChart.PairingSide` consists of a lattice Y, a lattice C (`paramLattice`) and
an O-linear map α (`cocycleMap`) from C to the crystalline cocycles Z_f(Y)
(`New.Period.crysCocycles`). These cocycles define an extension of the trivial lattice on
`S.paramLattice` by Y. All lattices are tensored with W(C^♭), on which ℤ × Γ acts with φ the
Frobenius, and `P` is a pairing of the lattices of two sides modulo p^m. The pairing lemma shows
that, for cocycles that pair safely, safe moves from (φx, φx') to (x, x') make a multiple `p ^ e` of
their cup product, read in ℚ̄_p^×, a coboundary.

On a Kummer chart let z be the coordinate, E a generator of ker θ and N the Kisin module. The ideal
J_l(i) is generated by a modulus r and by the multipliers s ∈ A_inf for which s times each constant
(the letter-i part of 1 ⊗ c, c ∈ C) lifts to the extension inside A_inf·φ^{l*}N. Elements of the
form p^κ E^s and z^a are shown to lie in it.

## Main definitions and results

* `New.Lift.Pairing.IsSafe`: a pair is safe if `p ^ e` times its pairing is small, that is, lies in
  the image `New.Lift.smallPart` of W(𝔪^♭).
* `New.Lift.Pairing.IsScaledCupCoboundary`: the cup product of the cocycles `S.cocycleMap c` and
  `p ^ e • S'.cocycleMap c'` is a coboundary.
* `New.Lift.Pairing.IsScaledCupCoboundary.of_isSafePath`: the pairing lemma, which derives this from
  a path of safe moves.
* `New.Lift.KummerChart.PairingSide.liftIdeal`, `New.Lift.KummerChart.PairingSide.KillsCokernel`:
  the ideal J_l(i); p^κ E^s lies in J_0(i) with r = 0.
* `New.Lift.KummerChart.PairingSide.exists_z_pow_mem_liftIdeal`: z^a ∈ J_0(i) with r = p^{κ+1} and
  (p − 1)a ≤ e(ω + κ), where the jumps are ≤ ω and e is the ramification index.
* `New.Lift.KummerChart.PairingSide.killsCokernel_of_isUnramified`: on an unramified chart with p ≥
  5, p^s E^t ∈ J_0(i), r = 0, when the jumps are ≤ (p − 3)(s + t).

Notions from other files:
* `New.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `New.Lift.KummerChart.JumpLattice`: a finite free O-module with an action of Γ, crystalline over
  the subgroup Γ' of the chart, with a finite set `jumpSet i` of integers holding its jumps at each
  letter i. Its `Ambient` is its tensor product with W(C^♭).
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart: the multiplicative group of the
  field with p^f elements inside C^♭, where f is the number `k.f` of the chart.
* `New.Lift.KummerChart.stdOrders`: the exponents (a, u) ↦ 0 for a < l and −u for a ≥ l, prescribed
  at φ^a E for the jump u.
* `New.Lift.KummerChart.JumpLattice.stdOrdersPart`: the elements of 𝒩, the Kisin module with all φ^a
  E inverted, that lie at the letter i and have the standard exponents of level l.
-/

noncomputable section

/-! ## The pairing lemma for scaled cup products -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.KummerChart _root_.Topology _root_.GRHReadable.New.Period.crysCocycles _root_.GRHReadable.New.Lift.FrobGroup _root_.Submodule _root_.GRHReadable.New.Selmer _root_.IsLocallyConstant _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] {O : Coeffs}

variable {k}
  {S S' : _root_.GRHReadable.New.Lift.KummerChart.PairingSide O}
  {e : ℕ}
  (P : Pairing S.toGalLattice S'.toGalLattice)
  (n : FrobGroup Γ)

/-- For `n` in ℤ × Γ and `x` in the extension lattice tensored with W(C^♭), the Y-component of
`n • x` is `n` applied to the Y-component of `x`, plus the cocycle of the Γ-component of `n` at
the C-component of `n • x`. -/
lemma wittFst_smul (x : S.extensionLattice.Ambient) :
    S.wittFst (n • x) = n • S.wittFst x + S.trivialLattice.wittMap S.kerLattice
      (LinearMap.fst O.O S.Carrier S.paramLattice.Carrier ∘ₗ extensionRep S.cocycleMap
        (FrobGroup.snd n) ∘ₗ
        LinearMap.inr O.O S.Carrier S.trivialLattice.Carrier) (n • S.projTrivial.wittMap x) := by
  -- Both sides are additive in `x`; on a pure tensor this is the formula for `extensionRep`.
  revert x
  refine diagTensor_induction fun a t ↦ ?_
  have h_fst : (extensionRep S.cocycleMap (FrobGroup.snd n) t).1 = S.ρ (FrobGroup.snd n) t.1 +
      (extensionRep S.cocycleMap (FrobGroup.snd n) (0, t.2)).1 := by simp [extensionRep]
  simp [h_fst]

/-- The extended pairing of a pairing P commutes with the action of ℤ × Γ. -/
lemma Pairing.smul_wittPairing (x : DiagTensor (Rep.of (overZp S.ρ)))
    (y : DiagTensor (Rep.of (overZp S'.ρ))) :
    n • P.wittPairing x y = P.wittPairing (n • x) (n • y) :=
  (baseChangePairing_map _ (P.modPairing_rho (FrobGroup.snd n)) x y).symm

/-- Let `Γ` map to G_p by an open embedding (`hj`), and let `a` and `a'` be crystalline cocycles of
the lattices Y and Y' of the sides `S` and `S'`. If on `k.subgroup` their cup product under `P` is
the coboundary of a function `κ` that vanishes near `1`, then `P.IsCupCoboundary a a'`: on all of
`Γ` the image of the cup product in ℚ̄_p^× is the coboundary of a continuous cochain. -/
lemma Pairing.isCupCoboundary_of_eq_coboundary [TopologicalSpace Γ]
    (hj : IsOpenEmbedding Γ.overGp.toGp) (a : crysCocycles S.ρ) (a' : crysCocycles S'.ρ)
    (κ : k.subgroup → QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hκ_near : ∀ᶠ h : k.subgroup in 𝓝 1, κ h = 0)
    (h_coboundary : ∀ g h : k.subgroup,
      P.modPairing ((a : Γ → S.Carrier) g) (S'.ρ g ((a' : Γ → S'.Carrier) h)) =
        charRep (QuotSpan ((p : ℤ_[p]) ^ P.exponent)) χ (g : Γ) (κ h) - κ (g * h) + κ g) :
    P.IsCupCoboundary a a' := by
  -- The class of the cup product `b` on `Γ` is killed by the index of `k.subgroup`; it is also
  -- killed by `p ^ m`, and the two are coprime.
  have h_local := isLocalGalois_of_isOpenEmbedding hj
  have h_dvd {T : _root_.GRHReadable.New.Lift.KummerChart.PairingSide O} {z : Γ → T.Carrier} (hz : z ∈ crysCocycles T.ρ) :
      ∀ᶠ g in 𝓝 (1 : Γ), ∃ v : T.Carrier, z g = p ^ P.exponent • v :=
    (nearOne_eq_nhds_one hj).ge (eventually_eq_pow_smul T.inClass.isPotentiallyCrystalline hz
      P.exponent)
  rcases a, a' with ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩
  have h_open : IsOpen (k.subgroup : Set Γ) :=
    k.subgroup.isOpen_of_mem_nhds (g := 1)
      ((nearOne_eq_nhds_one hj).ge (k.nearOne_le Subtype.property))
  let b (q : Γ × Γ) : QuotSpan ((p : ℤ_[p]) ^ P.exponent) :=
    P.modPairing (a q.1) (S'.ρ q.1 (a' q.2))
  -- The cocycle `b` is read in `ℚ̄_p^×` as a discrete `Γ`-module, through `zmodPowToUnits`.
  let D : DiscreteModule ℤ Γ :=
    (unitsModule (Gp p) (K := ℚ_[p]) (Ω := PadicAlgCl p)).restrictAlong ⟨toGp, hj.continuous⟩
  -- `b` is locally constant, as all changes near `1` are multiples of `p ^ m`, and is a cocycle.
  have h_cocycle : zmodPowToUnits P.exponent ∘ b ∈ Z2 D.ρ := by
    refine ⟨((iff_eventually_eq _).2 fun q ↦ ?_).continuous, ?_⟩
    · rw [← map_mul_left_nhds_one q]
      refine (((h_dvd ha).and (h_dvd (coboundary_mem (a' q.2)))).prod_nhds (h_dvd ha')).mono ?_
      rintro ⟨g, h⟩ ⟨⟨⟨z, hz⟩, u, hu⟩, z', hz'⟩
      -- `↓`, as the multiples would otherwise become products first.
      simp [b, apply_mul ha, apply_mul ha', hz, hz', eq_add_of_sub_eq hu, ↓nsmul_quot_eq_zero]
    · -- `nsmul_eq_mul` would hide the multiples that `nsmul_zmodPowToUnits` removes.
      simp [D, b, map_cyclotomicGp_smul _ nsmul_zmodPowToUnits, apply_mul ha, apply_mul ha',
        modPairing_rho, Units.smul_def, -nsmul_eq_mul]
  let cls : D.H2 := ⟦⟨zmodPowToUnits P.exponent ∘ b, h_cocycle⟩⟧
  -- Near `1` both `κ h` and `b (g, h)` vanish, so `κ` is locally constant.
  have h_cont : Continuous (zmodPowToUnits P.exponent ∘ κ) := by
    refine (isLocallyConstant_of_eventually_mul
      (.mono (hκ_near.and (continuousAt_subtype_val (h_dvd ha'))) ?_)).continuous
    rintro h ⟨hκ_zero, z', hz'⟩ g
    have h_eq : κ (g * h) = κ g := by
      simpa [hz', ↓nsmul_quot_eq_zero, hκ_zero, eq_neg_add_iff_add_eq] using h_coboundary g h
    simp [h_eq]
  -- On `k.subgroup` the cocycle is the coboundary of `zmodPowToUnits P.exponent ∘ κ`.
  have h_units (g h : k.subgroup) : zmodPowToUnits P.exponent (b (g, h)) = D.ρ g
    (zmodPowToUnits P.exponent (κ h)) -
      zmodPowToUnits P.exponent (κ (g * h)) + zmodPowToUnits P.exponent (κ g) := by
    simpa [D, b, charRep, map_cyclotomicGp_smul _ nsmul_zmodPowToUnits] using
      congrArg (zmodPowToUnits P.exponent) (h_coboundary g h)
  -- The class restricts to zero on `k.subgroup`, so the index kills it (corestriction).
  have h_index : k.subgroup.index • cls = 0 := by
    have h_res : D.resH2 k.subgroup cls = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨_, h_cont, h_units⟩
    exact D.index_smul_eq_zero_of_resH2 ⟨k.subgroup, h_open⟩ h_res
  have h_pow : p ^ P.exponent • cls = 0 := by
    have h_kill : p ^ P.exponent • (⟨_, h_cocycle⟩ : Z2 D.ρ) = 0 := by
      exact Subtype.ext (funext fun q ↦ nsmul_zmodPowToUnits (b q))
    exact congrArg (Quotient.mk _) h_kill
  have h_zero : cls = 0 :=
    (nsmul_eq_zero_iff_of_coprime (k.index_coprime.pow_right _)).1 ⟨h_index, h_pow⟩
  have h_B2 : zmodPowToUnits P.exponent ∘ b ∈ B2 (unitsRep.comp toGp) := by
    exact Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h_zero)
  exact h_B2

/-- `smul_comm` oriented for `simp`: an element of `FrobGroup Γ` moves inside any commuting
scalar `a`. -/
lemma smul_smul_frobGroup_comm {N M : Type} [SMul N M] [SMul (FrobGroup Γ) M]
    [SMulCommClass (FrobGroup Γ) N M] (n : FrobGroup Γ) (a : N) (z : M) : n • a • z = a • n • z :=
  smul_comm n a z

/-- Near `1` (the filter `nearOne Γ`) the group fixes each element of W(C^♭) ⊗ ℤ/p^m(1) up to an
element of `smallPart m`, the image of W(𝔪^♭). -/
lemma eventually_smul_sub_mem_smallPart {m : ℕ}
    (y : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :
    ∀ᶠ g : Γ in nearOne Γ, inr g • y - y ∈ smallPart m := by
  -- The cyclotomic character is trivial modulo `p ^ m` near `1`.
  have h_crys : IsAdmissible (charRep ℤ_[p] (χ : Γ →* ℤ_[p]ˣ)) (nearOne Γ) :=
    isAdmissible_of_cyclotomicGp_zpow 1 fun g a ↦ by simp [charRep]
  have h_mod (t : Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) (χ : Γ →* ℤ_[p]ˣ))) :
      ∀ᶠ g : Γ in nearOne Γ, ∃ w : QuotSpan ((p : ℤ_[p]) ^ m),
        charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ g t - t = p ^ m • w := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
    filter_upwards [eventually_eq_pow_smul h_crys (coboundary_mem a) m] with g ⟨w, hw⟩
    exact ⟨Ideal.Quotient.mk _ w, congrArg (Ideal.Quotient.mk _) hw⟩
  exact TateTwist.eventually_map_smul_sub_mem_smallPart h_mod LinearMap.id y

/-- A step of the pairing lemma. Let `x`, `w` lie over `p ^ e₁ • c` and `x'`, `w'` over
`p ^ e₂ • c'`, let `B z` be `p ^ e` times the pairing with the component of `z` in Y, and let `y`
solve `(φ - 1) y = B w (φ x' - w') + B x (w' - x')`. If the moves are safe (`h_path`), then for `g`
in `k.subgroup` the value `f g` of the cochain `f` of `hf`, which is corrected by the coboundary
`n • y - y`, is fixed by `φ` up to an element of `smallPart P.exponent`, the image of `W(𝔪^♭)`. -/
lemma Pairing.phi_smul_sub_mem_smallPart {e₁ e₂ : ℕ} {c : S.paramLattice} {c' : S'.paramLattice}
    {x w : S.extensionLattice.Ambient} {x' w' : S'.extensionLattice.Ambient}
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hw : S.projTrivial.wittMap w = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (hw' : S'.projTrivial.wittMap w' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_path : P.IsSafePath e (φ • x) w x (φ • x') w' x')
    (B : S.extensionLattice.Ambient → DiagTensor (Rep.of (overZp S'.ρ)) →ₗ[WittCFlat]
      DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hB : ∀ z : S.extensionLattice.Ambient, B z = p ^ e • P.wittPairing (S.wittFst z))
    (y : DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hy : B w (S'.wittFst (φ • x' - w')) + B x (S'.wittFst (w' - x')) = φ • y - y)
    (f : FrobGroup Γ → DiagTensor (Rep.of
      (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hf : ∀ n : FrobGroup Γ, f n = B (n • x) (n • S'.wittFst x') -
      n • (B x (S'.wittFst x') - y) - B x (S'.wittFst (n • x' - x')) - y) (g : k.subgroup) :
    φ • f (inr (g : Γ)) - f (inr (g : Γ)) ∈ smallPart P.exponent := by
  -- The left side is a signed sum of the pairings of the four safe moves.
  let g₀ : k.galMonoid := ⟨inr (g : Γ), g, rfl⟩
  -- As `g` commutes with `φ`, the defining equation of `y` rewrites the part of `f` that has `y`.
  have h_y : φ • (inr (g : Γ) • y - y) - (inr (g : Γ) • y - y) =
      inr (g : Γ) • (B w (S'.wittFst (φ • x' - w')) + B x (S'.wittFst (w' - x'))) -
        (B w (S'.wittFst (φ • x' - w')) + B x (S'.wittFst (w' - x'))) := by
    rw [hy]
    simp [smul_sub, smul_smul, (commute_phi _).eq]
    abel
  have h_moves : φ • f (inr (g : Γ)) - f (inr (g : Γ)) =
      B (g₀ • w - w) (S'.wittFst (g₀ • (φ • x' - w'))) -
        B (φ • x - w) (S'.wittFst (g₀ • φ • x' - φ • x')) -
        B (w - x) (S'.wittFst (g₀ • w' - w')) + B (g₀ • x - x) (S'.wittFst (g₀ • (w' - x'))) := by
    -- What is left after inserting `h_y` follows from the bilinearity of `B`.
    linear_combination (norm := skip) h_y
    simp +zetaDelta [k.galMonoid.smul_def, hB, hf, hx, hw, hx', hw', smul_smul_frobGroup_comm,
      (commute_phi _).eq, wittFst_smul, extensionRep, smul_smul, smul_sub, smul_wittPairing,
      MonoidHom.map_one, sub_eq_zero]
    abel
  rw [h_moves, hB, hB, hB, hB]
  exact add_mem (sub_mem (sub_mem (h_path.isSafeMoveSnd_start g₀) (h_path.isSafeMoveFst_start g₀))
    (h_path.isSafeMoveFst_end g₀))
    (h_path.isSafeMoveSnd_end g₀)

/-- A step of the pairing lemma. Let `x`, `x'` lie over `p ^ e₁ • c`, `p ^ e₂ • c'`, and suppose
that for all `g`, `h` in `Γ'` `p ^ e₃` times the pairing of `g x - x` and `g (h x' - x')` is small
(`IsSafeMoveSnd`). Here `wittFst` takes the component in the lattice Y and `wittPairing` is the
`W(C^♭)`-bilinear extension of `P.modPairing`. Let `B z` be `p ^ e₃` times the pairing with that
component of `z`, let `f` be the corrected cochain of `hf` and `p ^ e = p ^ (e₁ + e₂ + e₃) * r`. If
on `k.subgroup` each `f g` is the constant `1 ⊗ κ g` up to a small element, then on `k.subgroup` the
cup product of `S.cocycleMap c` and `S'.cocycleMap c'`, times `p ^ e`, is `r` times the coboundary
of `κ`. -/
lemma Pairing.nsmul_modPairing_eq_coboundary {e₁ e₂ e₃ r : ℕ} {c : S.paramLattice}
    {c' : S'.paramLattice} {x : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient}
    (hr : p ^ e = p ^ (e₁ + e₂ + e₃) * r)
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_cocycles : ∀ h : k.galMonoid, P.IsSafeMoveSnd e₃ x (h • x' - x'))
    (B : S.extensionLattice.Ambient → DiagTensor (Rep.of (overZp S'.ρ)) →ₗ[WittCFlat]
      DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hB : ∀ z : S.extensionLattice.Ambient, B z = p ^ e₃ • P.wittPairing (S.wittFst z))
    (y : DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (f : FrobGroup Γ → DiagTensor (Rep.of
      (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hf : ∀ n : FrobGroup Γ, f n = B (n • x) (n • S'.wittFst x') -
      n • (B x (S'.wittFst x') - y) - B x (S'.wittFst (n • x' - x')) - y)
    (κ : k.subgroup → QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hκ : ∀ g : k.subgroup, f (inr (g : Γ)) - DiagTensor.mk 1 (κ g) ∈ smallPart P.exponent)
    (g h : k.subgroup) :
    p ^ e • P.modPairing ((S.cocycleMap c : Γ → S.Carrier) g)
      (S'.ρ g ((S'.cocycleMap c' : Γ → S'.Carrier) h)) =
      r • (charRep (QuotSpan ((p : ℤ_[p]) ^ P.exponent)) χ (g : Γ) (κ h) - κ (g * h) + κ g) := by
  -- Expand the coboundary of `f`, then replace `f` by the constants `1 ⊗ κ`: the error is a small
  -- constant, so it vanishes.
  have h_cup : DiagTensor.mk 1 (p ^ (e₁ + e₂ + e₃) • P.modPairing ((S.cocycleMap c).1 g)
      (S'.ρ g ((S'.cocycleMap c').1 h))) =
        B (inr g.1 • x - x) (S'.wittFst (inr g.1 • (inr h.1 • x' - x'))) +
          (inr g.1 • f (inr h.1) - f (inr (g * h).1) + f (inr g.1)) := by
    -- `nsmul_eq_mul` would turn the multiples into products before `smul_smul` can collect them.
    simp [hB, hf, hx, hx', smul_smul_frobGroup_comm, apply_mul (S.cocycleMap c).property,
      apply_mul (S'.cocycleMap c').property, pow_add, mul_comm, mul_left_comm, mul_assoc,
      -nsmul_eq_mul, smul_sub, wittFst_smul, extensionRep, smul_smul, smul_wittPairing]
    abel
  let δ (g : k.subgroup) := f (inr g.1) - DiagTensor.mk 1 (κ g)
  have h_δ : inr g.1 • δ h - δ (g * h) + δ g ∈ smallPart P.exponent :=
    add_mem (sub_mem (smul_mem_smallPart g.1 (hκ h)) (hκ (g * h))) (hκ g)
  have h_diff : DiagTensor.mk 1 (p ^ (e₁ + e₂ + e₃) • P.modPairing ((S.cocycleMap c).1 g)
      (S'.ρ g ((S'.cocycleMap c').1 h)) - (charRep _ χ g.1 (κ h) - κ (g * h) + κ g)) =
        B (inr g.1 • x - x) (S'.wittFst (inr g.1 • (inr h.1 • x' - x'))) +
          (inr g.1 • δ h - δ (g * h) + δ g) := by
    rw [map_sub, h_cup]
    simp [δ, smul_sub]
    abel
  have h_small : B (inr g.1 • x - x) (S'.wittFst (inr g.1 • (inr h.1 • x' - x'))) ∈
      smallPart P.exponent := by
    rw [hB]
    exact h_cocycles ⟨_, h, rfl⟩ ⟨_, g, rfl⟩
  have h_eq : p ^ (e₁ + e₂ + e₃) • P.modPairing ((S.cocycleMap c).1 g)
      (S'.ρ g ((S'.cocycleMap c').1 h)) = charRep _ χ g.1 (κ h) - κ (g * h) + κ g := by
    refine eq_of_sub_eq_zero (TateTwist.eq_zero_of_mk_one_mem_smallPart ?_)
    rw [h_diff]
    exact add_mem h_small h_δ
  rw [hr, mul_comm (p ^ (e₁ + e₂ + e₃)) r, mul_smul, h_eq]

/-- The pairing lemma. Let `x`, `w` lie over `p ^ e₁ • c` and `x'`, `w'` over `p ^ e₂ • c'`. Call a
move of one component safe if, with the other at rest, `p ^ e₃` times the pairing of the moved part
with the change of the other under each `g` in `Γ'` lies in the image of `W(𝔪^♭)`. Assume that the
moves by `h x' - x'`, `h` in `Γ'`, are safe with `x` at rest, and that four safe moves lead from
`(φ x, φ x')` by `w` and `w'` to `(x, x')` (`IsSafePath`). Then, for `e ≥ e₁ + e₂ + e₃` and any
topology on `Γ` for which `Γ → G_p` is an open embedding, the cup product of the cocycles
`S.cocycleMap c` and `p ^ e • S'.cocycleMap c'`, read in ℚ̄_p^×, is a coboundary. -/
lemma Pairing.IsScaledCupCoboundary.of_isSafePath {e₁ e₂ e₃ : ℕ} {c : S.paramLattice}
    {c' : S'.paramLattice}
    (x w : S.extensionLattice.Ambient) (x' w' : S'.extensionLattice.Ambient) (he : e₁ + e₂ + e₃ ≤ e)
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hw : S.projTrivial.wittMap w = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (hw' : S'.projTrivial.wittMap w' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_cocycles : ∀ h : k.galMonoid, P.IsSafeMoveSnd e₃ x (h • x' - x'))
    (h_path : P.IsSafePath e₃ (φ • x) w x (φ • x') w' x') :
    P.IsScaledCupCoboundary e c c' := by
  -- Solve `(φ - 1) y = B w (φ x' - w') + B x (w' - x')` and correct the natural cochain by `y` to
  -- get `f`. The safe moves make `(φ - 1) (f g)` small, so `f g ≡ κ g ∈ ℤ/p^m(1)`, and on
  -- `k.subgroup` the cup product of `S.cocycleMap c` and `p ^ e • S'.cocycleMap c'` is a multiple
  -- of the coboundary of `κ`.
  -- By definition, the conclusion is about each topology on `Γ` with `Γ → G_p` an open embedding.
  intro (topΓ : TopologicalSpace Γ) (hj : IsOpenEmbedding Γ.overGp.toGp)
  obtain ⟨r, hr⟩ : p ^ (e₁ + e₂ + e₃) ∣ p ^ e := pow_dvd_pow p he
  let B (y : S.extensionLattice.Ambient) := p ^ e₃ • P.wittPairing (S.wittFst y)
  have h_dvd {T : _root_.GRHReadable.New.Lift.KummerChart.PairingSide O} {z : Γ → T.Carrier} (hz : z ∈ crysCocycles T.ρ) :
      ∀ᶠ g in nearOne Γ, ∃ v : T.Carrier, z g = p ^ P.exponent • v :=
    eventually_eq_pow_smul T.inClass.isPotentiallyCrystalline hz P.exponent
  obtain ⟨y, hy⟩ : ∃ y, B w (S'.wittFst (φ • x' - w')) + B x (S'.wittFst (w' - x')) = φ • y - y :=
    TateTwist.exists_eq_phi_smul_sub _
  let f (n : FrobGroup Γ) := B (n • x) (n • S'.wittFst x') - n • (B x (S'.wittFst x') - y) -
    B x (S'.wittFst (n • x' - x')) - y
  -- As `(φ - 1) (f g)` is small, `f g` is a constant `1 ⊗ κ g` up to a small element.
  have h_const (g : k.subgroup) : ∃ t : QuotSpan ((p : ℤ_[p]) ^ P.exponent),
      f (inr (g : Γ)) - DiagTensor.mk 1 t ∈ smallPart P.exponent :=
    TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem <|
      P.phi_smul_sub_mem_smallPart hx hw hx' hw' h_path B (fun _ ↦ rfl) y hy f (fun _ ↦ rfl) g
  choose κ hκ using h_const
  have h_coboundary (g h : k.subgroup) : P.modPairing ((S.cocycleMap c).1 g)
    (S'.ρ g ((p ^ e • S'.cocycleMap c').1 h)) =
      charRep _ χ g.1 ((r • κ) h) - (r • κ) (g * h) + (r • κ) g := by
    simpa [smul_sub, -nsmul_eq_mul] using P.nsmul_modPairing_eq_coboundary hr hx hx' h_cocycles
      B (fun _ ↦ rfl) y f (fun _ ↦ rfl) κ hκ g h
  have h_smallB : ∀ᶠ g : Γ in nearOne Γ,
      B x (inr g • S'.wittFst x' - S'.wittFst x') ∈ smallPart P.exponent :=
    TateTwist.eventually_map_smul_sub_mem_smallPart (fun y ↦ h_dvd (coboundary_mem y)) (B x) _
  have h_restrict {Q : Γ → Prop} (hQ : ∀ᶠ g in nearOne Γ, Q g) :
      ∀ᶠ h : k.subgroup in 𝓝 1, Q h :=
    continuousAt_subtype_val ((nearOne_eq_nhds_one hj).ge hQ)
  -- Near `1` the cochain `f` is small, so `κ` vanishes.
  have hκ_near : ∀ᶠ h : k.subgroup in 𝓝 1, (r • κ) h = 0 := by
    filter_upwards [h_restrict (h_dvd (S.cocycleMap c).property),
      h_restrict (h_dvd (S'.cocycleMap c').property), h_restrict h_smallB,
      h_restrict (eventually_smul_sub_mem_smallPart y)] with h ⟨z, hz⟩ ⟨z', hz'⟩ hB hy'
    -- The cocycle terms are multiples of `p ^ m`, which kills the target of `B x`.
    have h_f : f (inr h.1) = inr h.1 • y - y -
        B x (inr h.1 • S'.wittFst x' - S'.wittFst x') := by
      simp +zetaDelta [hx, hx', smul_smul_frobGroup_comm, hz, hz', TateTwist.pow_smul_eq_zero,
        smul_sub, wittFst_smul, extensionRep, smul_wittPairing]
      abel
    have hf_small : f (inr h.1) ∈ smallPart P.exponent := by
      rw [h_f]
      exact sub_mem hy' hB
    have h_small : DiagTensor.mk 1 (κ h) ∈ smallPart P.exponent := by
      simpa using sub_mem hf_small (hκ h)
    simp [TateTwist.eq_zero_of_mk_one_mem_smallPart h_small]
  exact P.isCupCoboundary_of_eq_coboundary hj (S.cocycleMap c) (p ^ e • S'.cocycleMap c') (r • κ)
    hκ_near h_coboundary

end New.Lift

/-!
## Elements p^κ E^s killing the cokernel on Kisin modules

The tool is that the operators α (g − 1)/zτ, with g ∈ Γ' and τ the element `tau` of A_inf, preserve
the ideals J_l(i) (`New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_eq_zTau_mul_smul_sub`), and
that at level one they may also be divided by E
(`New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_eq_mul_smul_sub`). One works modulo p^{κ+1} and
drops the modulus by Nakayama's lemma
(`New.Lift.KummerChart.PairingSide.liftIdeal_le_of_p_pow_mem`). Here `k.letterFrob` is i ↦ i^p, and
`L.withOrders i (stdOrders l)` is the letter-i part of A_inf·φ^{l*}N
(`New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`).
-/

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Lift.KummerChart.JumpLattice

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}

namespace PairingSide

/-- The `l`-th power of Frobenius sends the constant of `c ∈ C` at the letter `i` to its constant at
the letter `σ^l(i) = i ^ (p ^ l)`, where σ is `k.letterFrob`. -/
lemma phi_pow_smul_constantAt {S : PairingSide O} {l : ℕ} {i : Letter}
    (c : S.paramLattice.Carrier) :
    φ ^ l • S.constantAt i c = S.constantAt ((k.letterFrob ^ l) i) c := by
  simp [constantAt, smul_letterProj phi_pow_smul_letterTeich]

/-! ### Frobenius and the ideals -/

/-! ### Monomials in p, z and E that lie in the ideals -/

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SidePoints
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.Pairing end GRHReadable.New.Lift.Pairing
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jump windows, the gap condition and points of the sides of a Kummer chart

This file defines windows of integers in which the jumps of lattices in a Kummer chart are required
to lie. It defines the gap condition that `p` divides no non-zero integer near 0, `b` or `-b`, and
it bounds sums of `p`-adic valuations over two windows. For one side it defines deep elements of
the extension, operators of a given cost and points of the extension over constants, and moves
points by Frobenius. It also defines pairings of sides and the standard points, stops and rule
bound used by the walk.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  orders and a depth.
* `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_costs`: points exist, and their depth can
  be raised at a cost in powers of `p`.

Notions from other files:
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in O^♭.
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.Pairing.IsSafe`: the pair (w, y) is safe for κ if p^κ times the pairing of the first
  components of w and y lies in the image of W(𝔪^♭).

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work.
-/

noncomputable section

/-! ## Low and far windows of jumps, the gap condition, valuation sums -/

/-!
## Points of a side and safe-move criteria for pairings

A side `S` (`New.Lift.KummerChart.PairingSide`) is a lattice `Y` with crystalline cocycles indexed
by a lattice `C`. These cocycles define the extension `S.extensionLattice` of the trivial lattice
`S.trivialLattice` by `S.kerLattice` (that is, `Y`). All of these are taken over `W(C^♭)` and cut
into letters `i`.

`L.withOrders i o` holds the elements at the letter `i` with orders at least `o a u` (`a` stands for
the prime `φ ^ a E`, `u` is a jump), `i.stepBack a` is the letter `a` steps before `i`, `k.zTauUnit`
is `z τ`, and `k.galMonoid` is the group `Γ'` of the chart.

The invariant forms `L.forms` are the `Ainf`-linear maps `μ` from `W(C^♭) ⊗ L` to `BdR` that are
`Γ'`-equivariant on `1 ⊗ L`. Such a form has type `u` at a letter if it sends the part of `1 ⊗ L` at
that letter into `hodgeFil (-u)`, where `hodgeFil n` is `tⁿ B_dR⁺`.
-/

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Lift.Pairing _root_.Equiv _root_.Fintype _root_.LinearMap _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

namespace PairingSide

section Definitions

lemma stepBack_zero (i : k.Letter) : i.stepBack 0 = i := rfl

/-! ### The extension, its kernel, and deep elements -/

/-! ### Operators of a cost, pairings of sides, and points -/

end Definitions

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

section Points

variable {c' : S'.paramLattice} {l κ s e e' : ℕ} {o o' o₁ o₂ o₃ : ℕ → ℤ → ℤ}
  {x w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}

/-- Over `W(C^♭)`, the inclusion of `Y` into the extension is a section of the first projection
`S.wittFst`, and its image lies over `0`. -/
@[simp]
lemma wittFst_inclKer : ∀ y : S.Ambient,
    S.wittFst (S.inclKer.wittMap y) = y ∧ S.projTrivial.wittMap (S.inclKer.wittMap y) = 0 :=
  diagTensor_induction (by simp)

/-- The pairing `P`, read on the first components of vectors of the two extensions, is balanced for
the multiplication by the root of unity `ζ` of `O`. -/
lemma wittPairing_wittFst_mulZeta (x : S.extensionLattice.Ambient)
    (y : S'.extensionLattice.Ambient) :
    P.wittPairing (S.wittFst (S.extensionLattice.mulZeta.wittMap x)) (S'.wittFst y) =
      P.wittPairing (S.wittFst x) (S'.wittFst (S'.extensionLattice.mulZeta.wittMap y)) := by
  revert x y
  exact diagTensor_induction fun _ _ ↦ diagTensor_induction (by simp [mulZeta, modPairing])

/-- The Teichmüller lifts `k.letterTeich` of two distinct letters differ by a unit of the ring `k.S`
of the chart. -/
lemma isUnit_letterTeich_sub {i j : k.Letter} (h_ne : j ≠ i) :
    IsUnit (k.letterTeich j - k.letterTeich i) := by
  change IsUnit (algebraMap (WittFq k.f) k.S (WittVector.teichmuller p j.val) -
    algebraMap (WittFq k.f) k.S (WittVector.teichmuller p i.val))
  rw [← map_sub]
  exact (isUnit_teichmuller_sub (Units.ext.mt h_ne)).map _

/-- Vectors of the two extensions that lie at distinct letters are orthogonal under `P`. -/
lemma wittPairing_wittFst_eq_zero_of_ne {i j : k.Letter} (h_ne : j ≠ i)
    {x : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient}
    (hx : x ∈ S.extensionLattice.letterPart j) (hy : y ∈ S'.extensionLattice.letterPart i) :
      P.wittPairing (S.wittFst x) (S'.wittFst y) = 0 := by
  -- `ζ` acts at a letter by its Teichmüller lift, and the lifts of `j` and `i` differ by a unit.
  have h_eq : k.letterTeich j • P.wittPairing (S.wittFst x) (S'.wittFst y) =
      k.letterTeich i • P.wittPairing (S.wittFst x) (S'.wittFst y) := by
    simpa [mem_letterPart_iff_mulZeta.1 hx, mem_letterPart_iff_mulZeta.1 hy] using
      wittPairing_wittFst_mulZeta (P := P) x y
  rw [← (isUnit_letterTeich_sub h_ne).smul_eq_zero, sub_smul, h_eq, sub_self]

/-- Let `P` be a pairing modulo `p ^ m` of two sides `S`, `S'` of the chart `k`, with lattices `Y`,
`Y'`, and let `κ` be a natural number. For each letter `i` let `u i`, `v i` be vectors in the parts
at `i` (`letterPart i`) of `W(C^♭)` tensored with the two extension lattices `Y × C`, `Y' × C'`. If
each pair `u i`, `v i` is safe for `P` and `κ`, that is, `p ^ κ` times the pairing of their
components in `Y` and `Y'` lies in the image of the ideal `W(𝔪^♭)` of Witt vectors over the maximal
ideal, then the pair of their sums over all letters is safe. -/
lemma isSafe_sum {u : k.Letter → S.extensionLattice.Ambient}
    {v : k.Letter → S'.extensionLattice.Ambient}
    (h_letter : ∀ i : k.Letter, u i ∈ S.extensionLattice.letterPart i ∧ v i ∈
      S'.extensionLattice.letterPart i)
    (h_safe : ∀ i : k.Letter, P.IsSafe κ (u i) (v i)) :
    P.IsSafe κ (∑ i : k.Letter, u i) (∑ i : k.Letter, v i) := by
  obtain ⟨hu, hv⟩ := forall_and.1 h_letter
  -- the terms at distinct letters vanish
  have h_sum : P.wittPairing (S.wittFst (∑ i, u i)) (S'.wittFst (∑ i, v i)) =
      ∑ i, P.wittPairing (S.wittFst (u i)) (S'.wittFst (v i)) := by
    simp only [map_sum, LinearMap.sum_apply]
    exact sum_congr _ _ fun i ↦
      sum_eq_single i fun j h_ne ↦ wittPairing_wittFst_eq_zero_of_ne h_ne (hu j) (hv i)
  rw [IsSafe, h_sum, smul_sum]
  exact sum_mem fun i _ ↦ h_safe i

/-! ### Strictness of the inclusion, and points of one side -/

/-- Let `x` lie in `S.pointsOver c i e o₁ o`: it lies over `p ^ e` times the constant of `c` at the
letter `i`, with orders `o₁`, and is fixed by `Γ'` modulo orders `o`. Then for `g` in `k.galMonoid`
the element `(g • x - x) / (z τ)` (`k.zTauUnit⁻¹ • (g • x - x)`) lies in `S.kerWithOrders i o`. -/
lemma zTauUnit_inv_smul_sub_mem_kerWithOrders (hx : x ∈ S.pointsOver c i e o₁ o) (g : k.galMonoid) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ S.kerWithOrders i o := by
  obtain ⟨x_mem, pr_x, -, x_deep⟩ := hx
  refine ⟨JumpLattice.zTauUnit_inv_smul_sub_mem_withOrders x_mem (x_deep g), ?_⟩
  simp [k.galMonoid.smul_def, pr_x, smul_comm, constantAt, gal_smul_letterProj]

/-- Let `φ` be the Frobenius and `S.pointsOver c j e o o'` the points over `p ^ e` times the
constant of `c` at the letter `j` with orders `o` that are fixed by `Γ'` modulo orders `o'` (the
depth). The power `φ ^ l` moves such a point at the letter `i.stepBack l`, `l` steps before `i`, to
a point at `i` over the same constant, with orders `shiftedOrders l 0 o` and depth
`shiftedOrders l 1 o'`. -/
lemma phi_pow_smul_mem_pointsOver (hw : w ∈ S.pointsOver c (i.stepBack l) e o o') :
    φ ^ l • w ∈ S.pointsOver c i e (shiftedOrders l 0 o) (shiftedOrders l 1 o') := by
  have ⟨w_mem, pr_w, w_exp, _⟩ := hw
  refine ⟨phi_pow_smul_mem_kisinLoc w_mem, ?_, phi_pow_smul_mem_withOrders w_exp, fun g ↦ ?_⟩
  · simp [pr_w, smul_comm, phi_pow_smul_constantAt, Perm.coe_inv]
  -- `g • w - w` is divisible by `k.zTau`, and `φ ^ l • k.zTau` vanishes at the levels `a < l`,
  -- which raises the order there from `0` to `1`
  have quot : φ ^ l • k.zTauUnit⁻¹ • (g • w - w) ∈
      S.extensionLattice.withOrders i (shiftedOrders l 0 o') :=
    phi_pow_smul_mem_withOrders (zTauUnit_inv_smul_sub_mem_kerWithOrders hw g).1
  have factor : g • φ ^ l • w - φ ^ l • w =
      (φ ^ l • k.zTau) • φ ^ l • k.zTauUnit⁻¹ • (g • w - w) := by
    simp [← frobGroup_smul_smul, ← zTauUnit_smul, smul_sub, smul_phi_pow_comm]
  rw [factor]
  refine mem_withOrders_of_mem_hodgeFil (smul_mem _ _ quot) fun a u hu h_lt μ hμ ↦ ?_
  -- the order to reach differs from the order of the quotient only at the levels below `l`
  have ha : a < l := by lia
  have h_zTau : phiInvToBdR a (φ ^ l • k.zTau) ∈ hodgeFil 1 := by
    rw [phiInvToBdR_mem_hodgeFil_one_iff, zTau, smul_mul']
    exact (frobE_dvd_phi_pow_tau ha).mul_right _
  simpa [ha] using mul_mem_hodgeFil h_zTau (quot.2 a u hu μ hμ)

end Points

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SafeMoves
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.Pairing end GRHReadable.New.Lift.Pairing
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Safe moves and the walk for pairings of sides of a Kummer chart

This file concerns two sides of a Kummer chart with a pairing `P` modulo `p ^ m`. From numerical
conditions on orders it derives safe moves. It then walks along Frobenius orbits to derive the
condition `New.Lift.Pairing.IsScaledCupCoboundary`. It shows that at plain cuts deep enough standard
points are stops, and it sorts jumps in the windows into sides that are down or up.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.SidePairing.isSafe_of_orders`: for `w`, `y` over `0`, the
  pairs `(z τ w, y)` and `(w, z τ y)` are safe (`New.Lift.Pairing.IsSafe`) if the orders of `w`, `y`
  and a point of the Tate dual side `New.Lift.Pairing.tateDualSide` add up to a positive number.
* `New.Lift.KummerChart.PairingSide.SidePairing.isSafeMoveFst_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.SidePairing.isSafeMoveSnd_of_killsCokernel`: the rule. A move is
  safe if a power of `p` times a power of `E` kills the cokernel of the Tate dual side and the
  orders of the move and the depth of the point at rest add up to at least `ruleBound`.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops`: the walk. Standard
  points at the cuts are carried along by Frobenius; at each cut one side moves to a stop, rests
  there while the other side moves, and goes on to its own point.
* `New.Lift.KummerChart.PairingSide.SidePairing.exists_mem_stopPoints_isSafeMoveSnd`,
  `New.Lift.KummerChart.PairingSide.SidePairing.exists_mem_stopPoints_isSafeMoveFst`: at a plain
  cut, where one side is down and the other is up, a deep enough standard point is a stop.

Notions from other files:
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  exponents and a depth.
* `New.Lift.KummerChart.PairingSide.stopPoints`: the points over `p ^ e c` with the exponents
  `stopOrders η l` of a stop, where one side rests while the other side moves.
* `New.Lift.KummerChart.PairingSide.ruleBound`: the least sum of the orders of a move and the depth
  of the point at rest that the rule for `l` allows.

## Relation to the literature

Explicit powers of p and of the Eisenstein polynomial kill cokernels of Kisin modules on crystalline
extensions, and Galois operators buy divisibility at known cost. A walk along Frobenius orbits makes
cup products of crystalline classes vanish up to powers of p, and these tools bound the loss above p
in the Selmer bound. Zero cokernel for weights of one sign, cup products via Ext and torsion bounds
by Sen operators are known in the literature. Related work: Čoupek–Gazaki–Marmora, Exactness
property of Breuil–Kisin functors and Bloch–Kato Selmer groups, 2026; Gao–Liu, Integral Sen theory
and integral Hodge filtration, 2024; Chang–Diamond, Extensions of rank one (φ,Γ)-modules and
crystalline representations, 2011.

The file `New.Congruences.Lifting.CutExponentBounds` applies the walk to two choices of cuts.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Lift.Pairing _root_.Equiv _root_.Fintype _root_.LinearMap _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

namespace PairingSide

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

section Points

variable {c' : S'.paramLattice} {l κ s e e' : ℕ} {o o' o₁ o₂ o₃ : ℕ → ℤ → ℤ}
  {x w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}

/-! ### Safe pairs and the walk -/

lemma mem_letterPart_of_mem_pointsOver (hx : x ∈ S.pointsOver c i e o o') :
    x ∈ S.extensionLattice.letterPart i := by
  obtain ⟨-, -, ⟨⟨-, x_letter⟩, -⟩, -⟩ := hx
  exact x_letter

open scoped _root_.Classical in
/-- If `l i` is the distance back from each letter `i` to the nearest cut strictly before it, then
`l i` is `1` if the letter one step before `i` is a cut, and one more than the distance from that
letter otherwise. -/
lemma eq_ite_add_one_of_isLeast_cut {cut : k.Letter → Prop} {l : k.Letter → ℕ}
    (h_least : ∀ i : k.Letter, IsLeast {a : ℕ | 0 < a ∧ cut (i.stepBack a)} (l i))
    (i : k.Letter) : l i = (if cut (i.stepBack 1) then 0 else l (i.stepBack 1)) + 1 := by
  have stepBack_succ (a : ℕ) : (i.stepBack 1).stepBack a = i.stepBack (a + 1) := rfl
  obtain ⟨⟨l_pos, l_cut⟩, l_min⟩ := h_least i
  obtain ⟨⟨-, prev_cut⟩, prev_min⟩ := h_least (i.stepBack 1)
  split_ifs with h_cut
  · exact le_antisymm (l_min ⟨one_pos, h_cut⟩) l_pos
  refine le_antisymm (l_min ⟨Nat.succ_pos _, by rwa [← stepBack_succ]⟩) ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l i = m + 1 := Nat.exists_eq_add_one.2 l_pos
  rw [hm] at l_cut ⊢
  have m_pos : 0 < m := by grind
  exact Nat.succ_le_succ (prev_min ⟨m_pos, by rwa [stepBack_succ]⟩)

end Points


/-- A point of the side `S` over `p ^ e c` at the letter `i` satisfies `LiesOver`: it is in the
part at `i` and projects to `p ^ e` times the constant of `c`. -/
lemma liesOver_of_mem_pointsOver {e : ℕ} {o d : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e o d) : S.LiesOver c i e x :=
  have ⟨_, x_over, _⟩ := hx
  ⟨mem_letterPart_of_mem_pointsOver hx, x_over⟩

/-- `φ ^ l` carries a point over `p ^ e c` at the letter `l` steps before `i` to a vector at `i`
over `p ^ e c`. -/
lemma liesOver_phi_pow_smul {e l : ℕ} {o d : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c (i.stepBack l) e o d) : S.LiesOver c i e (φ ^ l • x) :=
  liesOver_of_mem_pointsOver (phi_pow_smul_mem_pointsOver hx)

/-- If each `x i` lies at the letter `i` over `p ^ e` times the constant of `c` at `i`, then
`S.projTrivial.wittMap` sends `∑ i, x i` to `p ^ e • DiagTensor.mk 1 c`, as the letter projectors
sum to `1`. -/
lemma projTrivial_sum_of_liesOver {e : ℕ} {x : k.Letter → S.extensionLattice.Ambient}
    (hx : ∀ i : k.Letter, S.LiesOver c i e (x i)) :
    S.projTrivial.wittMap (∑ i : k.Letter, x i) = p ^ e • DiagTensor.mk 1 c := by
  simp [fun i ↦ (hx i).projTrivial_eq, ← smul_sum, constantAt, sum_letterProj]

/-- Let `P` be a pairing of the sides `S`, `S'`, and let `0 < l`. Let `x`, `x'` be standard points
(`standardPoints`) of `S`, `S'` over `p ^ e c`, `p ^ e' c'` at the letter `d` steps before `i`.
Their orders are `-u` on the line of jump `u`, lowered by `η` at the level `0`, and their depth is
`standardDepth t η l`. Let `p ^ κ * E ^ t` kill the cokernel of the Tate dual side `P.tateDualSide`
there (`KillsCokernel`), and let `φ` be the Frobenius. Then for every `g` in `k.galMonoid`,
`P.IsSafeMoveSnd κ` holds: the move of the second side by `g φ ^ d x' - φ ^ d x'` is safe while
`φ ^ d x` is at rest. -/
lemma SidePairing.isSafeMoveSnd_cocycle {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' η d l t : ℕ}
    {x : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient} (hl : 0 < l)
    (h_kill : P.tateDualSide.KillsCokernel (i.stepBack d) κ t)
    (hx : x ∈ S.standardPoints c (i.stepBack d) e t η l)
    (hx' : x' ∈ S'.standardPoints c' (i.stepBack d) e' t η l) (g : k.galMonoid) :
    P.IsSafeMoveSnd κ (φ ^ d • x) (g • φ ^ d • x' - φ ^ d • x') := by
  -- The depth of `x'` bounds the exponents of its cocycle; use the rule for `d`.
  have hy' := phi_pow_smul_mem_pointsOver hx'
  have ⟨_, _, _, h_deep⟩ := hy'
  have h_cocycle : g • φ ^ d • x' - φ ^ d • x' ∈
      S'.kerWithOrders i (shiftedOrders d 1 (standardDepth t η l)) :=
    ⟨h_deep g, by simpa [inv_smul_eq_iff] using (zTauUnit_inv_smul_sub_mem_kerWithOrders hy' g).2⟩
  refine P.isSafeMoveSnd_of_killsCokernel h_kill h_cocycle (phi_pow_smul_mem_pointsOver hx)
    fun a u _ v _ ↦ ?_
  simp only [ruleBound, shiftedOrders, standardDepth]
  split_ifs <;> omega

/-- The path that stays at `(x, x')` is safe: its four moves are zero. -/
lemma isSafePath_refl {P : S.SidePairing S'} {κ : ℕ} (x : S.extensionLattice.Ambient)
    (x' : S'.extensionLattice.Ambient) : P.IsSafePath κ x x x x' x' x' := by
  constructor <;> intro g <;> simp [IsSafe]

lemma smul_sub_mem_letterPart {x : S.extensionLattice.Ambient} (g : k.galMonoid)
    (hx : x ∈ S.extensionLattice.letterPart i) : g • x - x ∈ S.extensionLattice.letterPart i :=
  sub_mem ((gal_smul_mem_letterPart g).2 hx) hx

/-- Let `y i` and `x' i` lie in the parts of the letter `i`. If each move of the first side by `y i`
is safe with `x' i` at rest, then so is the move by their sum with the sum of the `x' i` at rest. -/
lemma isSafeMoveFst_sum {P : S.SidePairing S'} {κ : ℕ} {y : k.Letter → S.extensionLattice.Ambient}
    {x' : k.Letter → S'.extensionLattice.Ambient}
    (hy : ∀ i : k.Letter, y i ∈ S.extensionLattice.letterPart i)
    (hx' : ∀ i : k.Letter, x' i ∈ S'.extensionLattice.letterPart i)
    (h_safe : ∀ i : k.Letter, P.IsSafeMoveFst κ (y i) (x' i)) :
    P.IsSafeMoveFst κ (∑ i : k.Letter, y i) (∑ i : k.Letter, x' i) := by
  intro g
  rw [smul_sum, ← sum_sub_distrib]
  exact isSafe_sum (fun i ↦ ⟨hy i, smul_sub_mem_letterPart g (hx' i)⟩) fun i ↦ h_safe i g

/-- For a pairing `P` of the sides `S`, `S'`, let `x i` and `y' i` lie in `letterPart i`, the parts
of the letter `i`. Suppose each move of the second side by `y' i` is safe with `x i` at rest
(`P.IsSafeMoveSnd κ`). Then the move by the sum of the `y' i` is safe with the sum of the `x i` at
rest. -/
lemma isSafeMoveSnd_sum {P : S.SidePairing S'} {κ : ℕ} {x : k.Letter → S.extensionLattice.Ambient}
    {y' : k.Letter → S'.extensionLattice.Ambient}
    (hx : ∀ i : k.Letter, x i ∈ S.extensionLattice.letterPart i)
    (hy' : ∀ i : k.Letter, y' i ∈ S'.extensionLattice.letterPart i)
    (h_safe : ∀ i : k.Letter, P.IsSafeMoveSnd κ (x i) (y' i)) :
    P.IsSafeMoveSnd κ (∑ i : k.Letter, x i) (∑ i : k.Letter, y' i) := by
  intro g
  rw [smul_sum, smul_sum, ← sum_sub_distrib]
  exact isSafe_sum (fun i ↦ ⟨smul_sub_mem_letterPart g (hx i),
    (gal_smul_mem_letterPart g).2 (hy' i)⟩) fun i ↦ h_safe i g

/-- Safety is checked letter by letter. Let `S`, `S'` be sides of the chart `k` with pairing `P`. At
each letter `i` let `y i`, `w i`, `x i` lie over `p ^ e` times the constant of `c` at `i`
(`LiesOver`), likewise `y' i`, `w' i`, `x' i` over `p ^ e' c'`, and let `φ` map `∑ x i` and
`∑ x' i` to `∑ y i` and `∑ y' i`. A pair is safe if `p ^ κ` times its pairing lies in the image of
`W(𝔪^♭)`; a move of the first side by `v` with `q'` at rest is safe if the pairs of `v` and
`g • q' - q'` are safe, and one of the second side by `v'` with `q` at rest if those of `g • q - q`
and `g • v'` are. Let the cocycles of `x i` and `x' i` pair safely, and let four safe moves lead
from `(y i, y' i)` by `(w i, y' i)`, `(w i, w' i)` and `(x i, w' i)` to `(x i, x' i)`
(`IsSafePath`). Then the cup product of the cocycles of `c` and `p ^ N c'` is a coboundary
(`IsScaledCupCoboundary`) for `N ≥ e + e' + κ`. -/
lemma SidePairing.isScaledCupCoboundary_of_isSafePath {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' N : ℕ} {y w x : k.Letter → S.extensionLattice.Ambient}
    {y' w' x' : k.Letter → S'.extensionLattice.Ambient}
    (hy : ∀ i : k.Letter, S.LiesOver c i e (y i)) (hy' : ∀ i : k.Letter, S'.LiesOver c' i e' (y' i))
    (hw : ∀ i : k.Letter, S.LiesOver c i e (w i)) (hw' : ∀ i : k.Letter, S'.LiesOver c' i e' (w' i))
    (hx : ∀ i : k.Letter, S.LiesOver c i e (x i)) (hx' : ∀ i : k.Letter, S'.LiesOver c' i e' (x' i))
    (h_phi : φ • ∑ i : k.Letter, x i = ∑ i : k.Letter, y i)
    (h_phi' : φ • ∑ i : k.Letter, x' i = ∑ i : k.Letter, y' i)
    (h_cocycles : ∀ (i : k.Letter) (g : k.galMonoid), P.IsSafeMoveSnd κ (x i) (g • x' i - x' i))
    (h_path : ∀ i : k.Letter, P.IsSafePath κ (y i) (w i) (x i) (y' i) (w' i) (x' i))
    (hN : e + e' + κ ≤ N) : P.IsScaledCupCoboundary N c c' := by
  -- Sum the cocycles and each of the four moves over the letters, then apply the pairing lemma.
  have h_cocycle_sum (g : k.galMonoid) :
      P.IsSafeMoveSnd κ (∑ i, x i) (g • ∑ i, x' i - ∑ i, x' i) := by
    rw [smul_sum, ← sum_sub_distrib]
    exact isSafeMoveSnd_sum (fun i ↦ (hx i).mem_letterPart)
      (fun i ↦ smul_sub_mem_letterPart g (hx' i).mem_letterPart) fun i ↦ h_cocycles i g
  have h_path_sum :
      P.IsSafePath κ (∑ i, y i) (∑ i, w i) (∑ i, x i) (∑ i, y' i) (∑ i, w' i) (∑ i, x' i) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← sum_sub_distrib]
    · exact isSafeMoveFst_sum (fun i ↦ sub_mem (hy i).mem_letterPart (hw i).mem_letterPart)
        (fun i ↦ (hy' i).mem_letterPart) fun i ↦ (h_path i).isSafeMoveFst_start
    · exact isSafeMoveSnd_sum (fun i ↦ (hw i).mem_letterPart)
        (fun i ↦ sub_mem (hy' i).mem_letterPart (hw' i).mem_letterPart) fun i ↦
          (h_path i).isSafeMoveSnd_start
    · exact isSafeMoveFst_sum (fun i ↦ sub_mem (hw i).mem_letterPart (hx i).mem_letterPart)
        (fun i ↦ (hw' i).mem_letterPart) fun i ↦ (h_path i).isSafeMoveFst_end
    · exact isSafeMoveSnd_sum (fun i ↦ (hx i).mem_letterPart)
        (fun i ↦ sub_mem (hw' i).mem_letterPart (hx' i).mem_letterPart) fun i ↦
          (h_path i).isSafeMoveSnd_end
  rw [← h_phi, ← h_phi'] at h_path_sum
  exact .of_isSafePath P (∑ i, x i) (∑ i, w i) (∑ i, x' i) (∑ i, w' i) hN
    (projTrivial_sum_of_liesOver hx) (projTrivial_sum_of_liesOver hw)
    (projTrivial_sum_of_liesOver hx') (projTrivial_sum_of_liesOver hw')
    h_cocycle_sum h_path_sum

/-- The walk. Let `S` and `S'` be sides of the Kummer chart `k` over the coefficient ring `O`
(lattices `Y`, `Y'` with crystalline cocycles `S.cocycleMap c`, `S'.cocycleMap c'` indexed by
lattices `C`, `C'`), and let `P` pair `Y` and `Y'` modulo `p ^ P.exponent`. Letters are elements of
`k.Letter`. Some letters are cuts (`cut`); `i.stepBack a` is the letter `a` steps before `i`, `φ` is
the Frobenius and `E` is the Eisenstein polynomial of the chart. Assume:
* `hl_least`: the last cut before each letter `i` lies `l i` steps back.
* `h_kill`: at each cut `i`, `p ^ κ * E ^ t i` kills the cokernel of the Tate dual side
  `P.tateDualSide`, which is `Hom(Y ⊗ Y', O(1))` with the cocycle of `P`: it multiplies the
  constants at `i` into the image of the vectors of the extension with the standard orders of level
  `0`.
* `hx`, `hx'`: at each cut `i`, `x i` and `x' i` are standard points. They lie in the localized
  Kisin modules of the extensions of `C` by `Y` and of `C'` by `Y'`, over `p ^ e c` and `p ^ e' c'`.
  On the line of jump `u` their order is `-u`, lowered by `η` at the level `0`, and their depth is
  `-u`, raised by `t i` at the level `0` and by `η` at the levels below `l i`.
* `h_stop`: at each cut `i` one side has a stop, a point over the same constant with orders
  `stopOrders η (l i)`, which are `max 0 (-u - η)` at the levels below `l i` and `-u` from there on.
  While it rests there, the other side moves safely from `φ ^ l i` of its point at the cut before to
  its point at `i`.

Then for `N ≥ e + e' + κ` the cup product of `S.cocycleMap c` and `p ^ N • S'.cocycleMap c'` under
`P` is the coboundary of a continuous cochain. -/
lemma SidePairing.isScaledCupCoboundary_of_stops_oai {S S' : PairingSide O} {c : S.paramLattice}
    {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' η N : ℕ} (cut : k.Letter → Prop) (l t : k.Letter → ℕ)
    (x : k.Letter → S.extensionLattice.Ambient) (x' : k.Letter → S'.extensionLattice.Ambient)
    (hl_least : ∀ i : k.Letter, IsLeast {a : ℕ | 0 < a ∧ cut (i.stepBack a)} (l i))
    (h_kill : ∀ i : k.Letter, cut i → P.tateDualSide.KillsCokernel i κ (t i))
    (hx : ∀ i : k.Letter, cut i → x i ∈ S.standardPoints c i e (t i) η (l i))
    (hx' : ∀ i : k.Letter, cut i → x' i ∈ S'.standardPoints c' i e' (t i) η (l i))
    (h_stop : ∀ i : k.Letter, cut i →
      (∃ q ∈ S.stopPoints c i e η (l i),
        P.IsSafeMoveSnd κ q (φ ^ l i • x' (i.stepBack (l i)) - x' i)) ∨
      ∃ q' ∈ S'.stopPoints c' i e' η (l i),
        P.IsSafeMoveFst κ (φ ^ l i • x (i.stepBack (l i)) - x i) q')
    (hN : e + e' + κ ≤ N) : P.IsScaledCupCoboundary N c c' := by
  -- At a letter `i` take the points of the last cut up to `i`, `d i` steps back, and carry them to
  -- `i` by `φ ^ d i`. Applying `φ` to their sum gives the same sum with the last cut strictly
  -- before `i`. So off the cuts nothing moves, and at a cut there are the three moves.
  classical
  let d (i : k.Letter) : ℕ := if cut i then 0 else l i
  obtain ⟨hl_pos, hl_cut⟩ : (∀ i : k.Letter, 0 < l i) ∧ ∀ i : k.Letter, cut (i.stepBack (l i)) :=
    forall_and.1 fun i ↦ (hl_least i).1
  have hd_cut (i : k.Letter) : cut (i.stepBack (d i)) := by
    by_cases hi : cut i
    · simpa only [d, ite_eq_left hi, stepBack_zero] using hi
    · simpa only [d, ite_eq_right hi] using hl_cut i
  have h_phi {L : JumpLattice O} (z : k.Letter → L.Ambient) :
      φ • ∑ i, φ ^ d i • z (i.stepBack (d i)) = ∑ i, φ ^ l i • z (i.stepBack (l i)) := by
    rw [smul_sum, ← sum_comp k.letterFrob⁻¹]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_frob : k.letterFrob⁻¹ i = i.stepBack 1 := by simp
    have h_stepBack (a : ℕ) : (i.stepBack 1).stepBack a = i.stepBack (a + 1) := rfl
    have hl_succ : l i = d (i.stepBack 1) + 1 := eq_ite_add_one_of_isLeast_cut hl_least i
    rw [h_frob, h_stepBack, hl_succ, pow_succ' φ, mul_smul]
  have h_over {i : k.Letter} {a : ℕ} (ha : cut (i.stepBack a)) :
      S.LiesOver c i e (φ ^ a • x (i.stepBack a)) := liesOver_phi_pow_smul (hx _ ha)
  have h_over' {i : k.Letter} {a : ℕ} (ha : cut (i.stepBack a)) :
      S'.LiesOver c' i e' (φ ^ a • x' (i.stepBack a)) := liesOver_phi_pow_smul (hx' _ ha)
  have exists_path (i : k.Letter) :
      ∃ (w : S.extensionLattice.Ambient) (w' : S'.extensionLattice.Ambient),
      S.LiesOver c i e w ∧ S'.LiesOver c' i e' w' ∧
      P.IsSafePath κ (φ ^ l i • x (i.stepBack (l i))) w (φ ^ d i • x (i.stepBack (d i)))
        (φ ^ l i • x' (i.stepBack (l i))) w' (φ ^ d i • x' (i.stepBack (d i))) := by
    by_cases hi : cut i
    · simp only [d, ite_eq_left hi, pow_zero, one_smul, stepBack_zero]
      exact P.exists_isSafePath_of_stop (hl_pos i) (hl_pos _) (h_kill i hi) (h_kill _ (hl_cut i))
        (hx i hi) (hx' i hi) (hx _ (hl_cut i)) (hx' _ (hl_cut i)) (h_stop i hi)
    · simp only [d, ite_eq_right hi]
      exact ⟨φ ^ l i • x (i.stepBack (l i)), φ ^ l i • x' (i.stepBack (l i)),
        h_over (hl_cut i), h_over' (hl_cut i), isSafePath_refl _ _⟩
  choose w w' hw hw' h_path using exists_path
  have h_cocycles (i : k.Letter) (g : k.galMonoid) : P.IsSafeMoveSnd κ
      (φ ^ d i • x (i.stepBack (d i)))
      (g • φ ^ d i • x' (i.stepBack (d i)) - φ ^ d i • x' (i.stepBack (d i))) :=
    P.isSafeMoveSnd_cocycle (hl_pos _) (h_kill _ (hd_cut i)) (hx _ (hd_cut i)) (hx' _ (hd_cut i)) g
  exact P.isScaledCupCoboundary_of_isSafePath (fun i ↦ h_over (hl_cut i))
    (fun i ↦ h_over' (hl_cut i))
    hw hw' (fun i ↦ h_over (hd_cut i)) (fun i ↦ h_over' (hd_cut i)) (h_phi x) (h_phi x')
    h_cocycles h_path hN

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops_oai := @GRHReadable.New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops_oai
