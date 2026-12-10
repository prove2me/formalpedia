-- Prove2me | solution 1 for GRHReadable.New.RelationSetting.exists_hasFewCocycles_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:38:35.476795+00:00
-- url     : https://prove2.me/submissions/fdfbe80e-6a40-43ce-aba7-17ccdb7bafff

import Mathlib
import Definitions.hex_b9.hex_2a.Def_GRHReadableT106
import Theorems.hex_28.hex_5f.Thm_GRHReadable_New_DiscreteModule_FiniteKilledFixedInj_isHigmanProjective_of_coprime
import Theorems.hex_cf.hex_fa.Thm_GRHReadable_New_IsLargeLevel_SplitPlaces_card_trivialised_of_isHigmanProjective

section
-- module Solutions.GRHReadable.Lib.General.Topology
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.ZMod end GRHReadable.ZMod
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Open subgroups, a tube lemma, and procyclic images of ℓ-adic characters

This file collects auxiliary facts from topology and algebra. It characterises congruence modulo a
principal ideal `(a)` by divisibility of the difference by `a`.

## Main definitions and results

* `IsCompact.eventually_forall_mem`: a form of the tube lemma for a jointly continuous map of two
  variables, with the continuity hypothesis discharged by `fun_prop` by default.
* `New.Selmer.exists_procyclic_generator`: a continuous character of a compact group with values in
  1 + 4ℤ_ℓ has procyclic image.
* `MonoidHom.IsGeneratorModKer`: an element generates a topological group modulo the kernel of a
  homomorphism; `New.Selmer.exists_isGeneratorModKer` gives one for such a character of a profinite
  group.
-/

/-! ## Open subgroups, a tube lemma, and congruence modulo a principal ideal -/

/-! ## Procyclic images of ℓ-adic characters of compact groups -/

section ProcyclicImage

open _root_.PadicInt _root_.Filter _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.ZMod _root_.ZMod _root_.GRHReadable.Nat _root_.Nat _root_.Filter.Nat _root_.Units

open _root_.ZMod in
/-- The powers of 5 form a subgroup of index 2 in (ℤ/2^(k+2))ˣ. -/
lemma ZMod.index_zpowers_unitOfCoprime_five (k : ℕ) (h_coprime : Nat.Coprime 5 (2 ^ (k + 2))) :
    (zpowers (unitOfCoprime 5 h_coprime)).index = 2 := by
  have card_units : Nat.card (ZMod (2 ^ (k + 2)))ˣ = 2 * 2 ^ k := by
    simp [card_units_eq_totient, totient_prime_pow_succ Nat.prime_two (k + 1), ← pow_succ']
  have card_powers : Nat.card (zpowers (unitOfCoprime 5 h_coprime)) = 2 ^ k := by
    rw [Nat.card_zpowers, ← orderOf_units, coe_unitOfCoprime, Nat.cast_ofNat, orderOf_five]
  exact Nat.mul_right_cancel card_pos <| by rw [index_mul_card, card_units, card_powers]

/-- A continuous character κ of Γ with values in 1 + 4ℤ_ℓ admits a continuous character μ with
ker μ ≤ ker κ whose image modulo every ℓ^(k+2) is cyclic: κ itself for odd ℓ, κ² for ℓ = 2. -/
lemma New.Selmer.exists_isCyclic_range_toZModPow {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ μ : Γ →* ℤ_[ℓ]ˣ,
      (∀ k : ℕ, IsCyclic ((Units.map
        (toZModPow (k + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (k + 2))).toMonoidHom).comp μ).range) ∧
      Continuous μ ∧ μ.ker ≤ κ.ker := by
  obtain hℓ | rfl := em' (ℓ = 2)
  · -- A subgroup of the cyclic group (ℤ/ℓ^(k+2))ˣ is cyclic.
    have (n : ℕ) : IsCyclic (ZMod (ℓ ^ n))ˣ := isCyclic_units_of_prime_pow ℓ Fact.out hℓ n
    exact ⟨κ, fun k ↦ inferInstance, hκ, le_rfl⟩
  refine ⟨κ ^ 2, fun k ↦ ?_, by fun_prop, fun g hg ↦ ?_⟩
  · -- The powers of 5 have index 2 in (ℤ/2^(k+2))ˣ, so they contain all squares.
    have h_five : Nat.Coprime 5 (2 ^ (k + 2)) := by bound
    refine isCyclic_of_le (H' := zpowers (unitOfCoprime 5 h_five)) ?_
    rintro _ ⟨g, rfl⟩
    simp [sq_mem_of_index_two (index_zpowers_unitOfCoprime_five k h_five)]
  · -- κ(g) = ±1, and κ(g) = −1 would give 4 ∣ −2.
    have h_sq : (κ g).val ^ 2 = 1 := by simpa [← Units.val_pow_eq_pow_val] using hg
    have h_not_four : ¬(4 : ℤ_[2]) ∣ -1 - 1 :=
      mod_cast (pow_p_dvd_int_iff (p := 2) 2 (-2)).not.mpr (by norm_num)
    have h_ne : (κ g).val ≠ -1 := fun h ↦ h_not_four (by simpa only [h] using hκ_four g)
    exact Units.val_eq_one.mp ((sq_eq_one_iff.mp h_sq).resolve_right h_ne)

/-- Let ℓ be a prime and κ a continuous homomorphism from a compact group Γ to ℤ_ℓ^× with values in
1 + 4ℤ_ℓ (for odd ℓ this is no condition, as 4 is a unit of ℤ_ℓ; for ℓ = 2 it keeps κ away from
−1). Then κ has procyclic image: for some γ, every open subgroup S that contains γ and ker κ is all
of Γ. -/
lemma New.Selmer.exists_procyclic_generator {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] [ContinuousMul Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ γ : Γ, ∀ S : Subgroup Γ, κ.ker ≤ S → S.IsOpen → γ ∈ S → ∀ g : Γ, g ∈ S := by
  -- Replace κ by a μ with ker μ ≤ ker κ and cyclic image modulo every ℓ^(k+2), generated by
  -- μ(γ k). A cluster point δ of the γ k works: an open S ∋ δ holds γ k for arbitrarily large k,
  -- and an open S ≥ ker κ holds the kernel of μ modulo ℓ^(k+2) for large k.
  let red (k : ℕ) : ℤ_[ℓ]ˣ →* (ZMod (ℓ ^ (k + 2)))ˣ :=
    Units.map (toZModPow (k + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (k + 2))).toMonoidHom
  obtain ⟨μ, μ_cyclic, μ_cont, μ_ker⟩ := exists_isCyclic_range_toZModPow κ hκ hκ_four
  have exists_gen (k : ℕ) : ∃ γ : Γ, ∀ g : Γ,
      ∃ n : ℤ, (red k).comp μ γ ^ n = (red k).comp μ g := by
    obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := (μ_cyclic k).exists_generator
    exact ⟨γ, fun g ↦ (mem_zpowers_iff.mp (hγ ⟨_, g, rfl⟩)).imp fun n hn ↦ Subtype.ext_iff.mp hn⟩
  choose γ hγ using exists_gen
  obtain ⟨δ, hδ⟩ : ∃ δ : Γ, ClusterPt δ (atTop.map γ) := exists_clusterPt_of_compactSpace _
  refine ⟨δ, fun S S_ker S_open hδS g ↦ ?_⟩
  -- As Γ is compact, μ is a closed map, so S contains all x with μ(x) close to 1.
  have near_one : ∀ᶠ y : ℤ_[ℓ] in nhds 1, ∀ x ∈ (Units.val ∘ μ) ⁻¹' {y}, x ∈ S :=
    (Units.continuous_val.comp μ_cont).isClosedMap.eventually_nhds_fiber 1 fun x hx ↦
      S_open.mem_nhds (S_ker (μ_ker (Units.ext hx)))
  obtain ⟨ε, ε_pos, hε⟩ := Metric.eventually_nhds_iff.mp near_one
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (ℓ : ℝ) ^ (-(j : ℤ)) < ε := exists_pow_neg_lt ℓ ε_pos
  obtain ⟨k, hjk, hγS⟩ : ∃ k : ℕ, j ≤ k ∧ γ k ∈ S :=
    frequently_atTop.mp (hδ.frequently (S_open.mem_nhds hδS)) j
  -- μ(x) ≡ 1 modulo ℓ^(k+2), with j ≤ k, gives |μ(x) − 1| ≤ ℓ^(−j) < ε.
  have ker_le : ((red k).comp μ).ker ≤ S := fun x hx ↦ by
    have hx_one : toZModPow (k + 2) (μ x : ℤ_[ℓ]) = 1 := by simpa [red, Units.ext_iff] using hx
    have hle : j ≤ k + 2 := le_add_right hjk
    have hx_mem : (μ x : ℤ_[ℓ]) - 1 ∈ RingHom.ker (toZModPow j) := by
      simp [← cast_toZModPow j (k + 2) hle, hx_one]
    rw [ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, ← dist_eq_norm] at hx_mem
    exact hε (hx_mem.trans_lt hj) x rfl
  -- Modulo that kernel, g is a power of γ k.
  obtain ⟨n, hn⟩ := hγ k g
  have h_mem : (γ k ^ n)⁻¹ * g ∈ S := ker_le (by simp [-MonoidHom.coe_comp, hn])
  simpa using S.mul_mem (S.zpow_mem hγS n) h_mem

end ProcyclicImage
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.RelationsModL
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations modulo ℓ

A lower bound for the number of reductions modulo `ℓ` of the relations off a finite set `T` of
primes, for a module whose submodule of points killed by `ℓ` has order `ℓ`. Here the forms on the
points killed by `ℓ` are lifted to relations, and the cocycles killed by `ℓ` are bounded by the
count for `M[ℓ]`.

* `New.RelationSetting.reductions`: the reductions modulo `ℓ` of the relations off `T`.
* `New.RelationSetting.exists_pow_le_card_reductions`: the lower bound for their number.

Notions from other files:
* `New.RelationSetting`: a module `M` over `Gal(Ω/K)`, where `Ω` is the fixed algebraic closure in
  which the number field `K` is embedded (`EmbeddedNumberField K`), unramified outside a finite set
  `S` of primes and with trivial complex conjugations, with a chosen place `D.place v` above each
  prime `v`, with local conditions at `S` on its decomposition group that contain the coboundaries,
  and an open normal subgroup `U` that fixes `M` and the `m`-th roots of unity;
* `New.RelationSetting.cocycles`: the cocycles that satisfy the local conditions, vanish at complex
  conjugations and are unramified outside `S` and a given set of primes;
* `New.RelationSetting.relations`: the functions, supported on `U`, with values in the characters of
  `M`, that have the properties of restrictions of dual cocycles; those off `T` satisfy the
  reciprocity law with the cocycles ramified at finitely many split primes outside `T`;
* `New.IsLargeLevel.SplitPlaces`: a family of primes prime to the level that split in the field of
  an open normal subgroup, with places above them and Frobenius elements.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.IsLargeLevel

namespace IsLargeLevel.SplitPlaces

variable {K ι : Type} [Field K] [EmbeddedNumberField K] {ℓ m N : ℕ} [NeZero m]
  {U O : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
/-- Let `ℓ` divide `m` and let `O ⊇ U` fix the `ℓ`-th roots of unity. A family `s` of primes not
dividing `N` and split for `U` and `m` extends by two new primes to such a family for `O` and `ℓ`,
whose new Frobenius elements lie in the cosets `(x j)⁻¹ U` of two given elements `x j` of `O`. The
sets `I` and `I'` are the unions of the inertia groups above the other primes not dividing `N`. -/
lemma exists_add_two_primes [NeZero ℓ] [NeZero N]
    [Finite ι] (s : SplitPlaces (K := K) m N I U ι) (hm : ℓ ∣ m)
    (hUO : U.toSubgroup ≤ O.toSubgroup) (hO : ∀ g ∈ O, cyclotomicCharMod Ω ℓ g = 1) (x : Bool → O) :
    ∃ (I' : Set Gal(Ω/K)) (s' : SplitPlaces (K := K) ℓ N I' O (ι ⊕ Bool)),
      (∀ i : ι, s'.v (.inl i) = s.v i) ∧
      (∀ i : ι, s'.φ (.inl i) = s.φ i) ∧
      ∀ j : Bool, (x j).1 * s'.φ (.inr j) ∈ U := by
  -- Chebotarev: for `g` in `O`, a new prime other than `w` with a Frobenius in `g⁻¹ U`.
  have cheb (g : O) (w : FinPlace K) : ∃ v : FinPlace K, (v ≠ w ∧ ↑N ∉ v.1 ∧ ∀ i, s.v i ≠ v) ∧
      ∃ B : ClosurePlace, IsPlaceOver B v ∧ ∃ φ : Gal(Ω/K), g.1 * φ ∈ U ∧ IsFrob B v.q φ := by
    obtain ⟨v, hv, -, B, hB, φ, hφU, hφ, -⟩ :=
      chebotarev (U.isOpen.preimage (continuous_const_mul g.1)) ⟨g⁻¹, by simp⟩
        (((finite_natCast_mem N).union (Set.finite_range s.v)).insert w)
    exact ⟨v, by simpa using hv, B, hB, φ, hφU, hφ⟩
  -- The first new prime avoids an arbitrary prime, the second avoids the first.
  obtain ⟨v, B, φ, v_inj, hv⟩ :
      ∃ (v : Bool → FinPlace K) (B : Bool → ClosurePlace) (φ : Bool → Gal(Ω/K)),
        Injective v ∧ ∀ j, (↑N ∉ (v j).1 ∧ ∀ i, s.v i ≠ v j) ∧ IsPlaceOver (B j) (v j) ∧
          (x j).1 * φ j ∈ U ∧ IsFrob (B j) (v j).q (φ j) := by
    obtain ⟨v₁, ⟨-, hv₁⟩, B₁, hB₁, φ₁, hφ₁⟩ := cheb (x true) Classical.ofNonempty
    obtain ⟨v₀, ⟨h_ne, hv₀⟩, B₀, hB₀, φ₀, hφ₀⟩ := cheb (x false) v₁
    exact ⟨fun j ↦ cond j v₁ v₀, fun j ↦ cond j B₁ B₀, fun j ↦ cond j φ₁ φ₀,
      Bool.injective_iff.2 h_ne, Bool.forall_bool.2 ⟨⟨hv₀, hB₀, hφ₀⟩, hv₁, hB₁, hφ₁⟩⟩
  choose hv hB hφU hφ using hv
  let s' : SplitPlaces (K := K) ℓ N _ O (ι ⊕ Bool) :=
    { cyclotomicCharMod_eq_one := hO
      dvd_level := hm.trans s.dvd_level
      v := Sum.elim s.v v
      v_injective := s.v_injective.sumElim v_inj fun i j ↦ (hv j).2 i
      level_notMem := Sum.forall.2 ⟨s.level_notMem, fun j ↦ (hv j).1⟩
      valuationSubring := Sum.elim s.valuationSubring B
      isPlaceOver := Sum.forall.2 ⟨s.isPlaceOver, hB⟩
      φ := Sum.elim s.φ φ
      isFrob := Sum.forall.2 ⟨fun i ↦ ⟨(s.isFrob i).1, hUO (s.isFrob i).2⟩,
        fun j ↦ ⟨hφ j, (mul_mem_cancel_left (x j).2).1 (hUO (hφU j))⟩⟩
      mem_inertia_iff _ := .rfl
      inertiaGroup_le hv hB := (s.inertiaGroup_le hv hB).trans hUO
      principal_sup_idelesUnitOff F _ h :=
        s.principal_sup_idelesUnitOff F fun y hy g ↦ h hy (inclusion hUO g) }
  exact ⟨_, s', fun i ↦ rfl, fun i ↦ rfl, hφU⟩

/-- Descent of root detection from `m` to a divisor `ℓ`. Let `U ≤ O` and let the Frobenius elements
of `s` detect `m`-th roots: whatever they fix among the `m`-th roots of `N`-units of the field of
`U` is fixed by `U`. Then `U` also fixes every `ℓ`-th root `y` of an `N`-unit of the field of `O`
that they all fix. -/
lemma le_stabilizer (s : SplitPlaces (K := K) m N I U ι) (h_detect : s.FrobeniiDetectRoots)
    (hm : ℓ ∣ m) (hUO : U.toSubgroup ≤ O.toSubgroup) {y : DiscreteUnits Ω}
    (hy : ℓ • y ∈ fixedSUnits N O) (h_frob : ∀ i : ι, unitsRep (s.φ i) y = y) :
    U.toSubgroup ≤ MulAction.stabilizer Gal(Ω/K) y.toMul := by
  obtain ⟨m', rfl⟩ := hm
  have hyU : ℓ • y ∈ fixedSUnits N U := ⟨hy.1, fun g ↦ hy.2 (inclusion hUO g)⟩
  exact h_detect y (by simpa only [mul_nsmul] using nsmul_mem hyU m') h_frob

end IsLargeLevel.SplitPlaces

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)
  {ℓ : ℕ} [Fact ℓ.Prime]

/-- An element of the kernel of the action on `M[ℓ]` and `μ_ℓ` fixes the `ℓ`-th roots of unity. -/
lemma cyclotomicCharMod_eq_one_of_mem_ker_torsionAction {g : Gal(Ω/K)}
    (hg : g ∈ (torsionAction M ℓ).ker) : cyclotomicCharMod Ω ℓ g = 1 :=
  congrArg Prod.snd (MonoidHom.mem_ker.1 hg)

/-- The kernel of the action on `M[ℓ]` and `μ_ℓ` acts trivially on `M[ℓ]`. -/
lemma trivialOn_ker_torsionAction : (M.torsion ℓ).TrivialOn (torsionAction M ℓ).ker := fun _ hg a ↦
  DFunLike.congr_fun (congrArg (fun p ↦ Multiplicative.toAdd p.1) (MonoidHom.mem_ker.1 hg)) a

/-- If `ℓ ∣ m`, the subgroup `U` of the setting acts trivially on `M[ℓ]` and on the `ℓ`-th roots of
unity. -/
lemma le_ker_torsionAction (hm : ℓ ∣ m) : D.subgroup.toSubgroup ≤ (torsionAction M ℓ).ker :=
  fun g hg ↦
  MonoidHom.mem_ker.2 <| Prod.ext (AddEquiv.ext fun a ↦ Subtype.ext (D.apply_eq_of_mem g hg a.1))
    (cyclotomicCharMod_eq_one_of_dvd hm (D.cyclotomicCharMod_eq_one g hg))

/-- If `M[ℓ]` has order `ℓ`, the kernel of the action on `M[ℓ]` and `μ_ℓ` has index prime to `ℓ`:
the index divides `(ℓ - 1) ^ 2`. -/
lemma coprime_index_ker_torsionAction [Finite M] (h_card : Nat.card (M.torsion ℓ) = ℓ) :
    ℓ.Coprime (torsionAction M ℓ).ker.index := by
  have hℓ : ℓ.Prime := Fact.out
  have h_mul : Nat.card (Multiplicative (M.torsion ℓ)) = ℓ := h_card
  have h_aut : Nat.card (Multiplicative (AddAut (M.torsion ℓ))) = ℓ - 1 := by
    rw [← Nat.card_congr (MulAutMultiplicative (M.torsion ℓ)).toEquiv,
      (isCyclic_of_prime_card h_mul).card_mulAut, h_mul, Nat.totient_prime hℓ]
  have h_dvd : (torsionAction M ℓ).ker.index ∣ (ℓ - 1) ^ 2 := by
    grw [index_ker, card_subgroup_dvd_card, Nat.card_prod, h_aut, Nat.card_units, Nat.card_zmod, sq]
  have h_coprime : ℓ.Coprime (ℓ - 1) := (Nat.coprime_self_sub_right hℓ.one_le).2 (by simp)
  exact (h_coprime.pow_right 2).of_dvd_right h_dvd

section Procyclic

variable {κ : Gal(Ω/K) →* ℤ_[ℓ]ˣ}

/-- Let `κ` be continuous with values in `1 + 4 ℤ_ℓ`, so that the image of a closed subgroup `H` is
procyclic. Some `γ ∈ H` and `H ⊓ ker κ` generate `H` topologically: every open subgroup of `H` that
contains both is all of `H`. -/
lemma exists_generator_mod_ker (hκ : Continuous κ) (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1)
    (H : Subgroup Gal(Ω/K)) (hH : IsClosed (H : Set Gal(Ω/K))) :
    ∃ γ : H, ∀ F ≥ (κ.domRestrict H).ker, F.IsOpen → γ ∈ F → ∀ g : H, g ∈ F :=
  Selmer.exists_procyclic_generator (κ.domRestrict H) hκ.continuousOn.domRestrict
    fun g ↦ hκ_four g

/-- Let `κ` be continuous with values in `1 + 4 ℤ_ℓ`, let `ℓ ∣ m`, let `M[ℓ]` have order `ℓ`, and
let `ker κ` lie in `U ∪ U c⁻¹`. Adding two split primes to a family `s` whose Frobenius elements
detect roots gives a family `s'` of split primes for some open normal subgroup `O`. The primes of
`s` are among those of `s'`, and `M[ℓ]` has few cocycles for `s'`: at most `ℓ ^ (#ι + 3)`
cocycles trivialised above the level and infinity and on the inertia groups of the other primes.
That the Frobenius elements detect roots means that `U` fixes every `m`-th root of a `q`-unit of
its field that they all fix. -/
lemma exists_hasFewCocycles_torsion_oai (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) [Finite M] (hm : ℓ ∣ m) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
      (h_card : Nat.card (M.torsion ℓ) = ℓ)
    {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] {I : Set Gal(Ω/K)}
    (s : SplitPlaces (K := K) m q I D.subgroup ι) (h_detect : s.FrobeniiDetectRoots) :
    ∃ (O : OpenNormalSubgroup Gal(Ω/K)) (I' : Set Gal(Ω/K))
      (s' : SplitPlaces (K := K) ℓ q I' O (ι ⊕ Bool)), Set.range s.v ⊆ Set.range s'.v ∧
      (M.torsion ℓ).HasFewCocycles (PlaceAboveLevel q) I' (card ι + 3) := by
  classical
  -- Let `O ⊇ U` be the kernel of the action on `M[ℓ]` and `μ_ℓ`. It is generated by `U`, one
  -- element `γ`, and `c` if `c ∈ O`; the new Frobenius elements are their inverses modulo `U`.
  have hUO : D.subgroup.1.1 ≤ (torsionAction M ℓ).ker := D.le_ker_torsionAction hm
  let O : OpenNormalSubgroup Gal(Ω/K) := .mk
    ⟨(torsionAction M ℓ).ker, isOpen_mono hUO D.subgroup.1.2⟩
  obtain ⟨γ, hγ⟩ := exists_generator_mod_ker hκ hκ_four _ O.isClosed
  let x (j : Bool) : O := cond j γ (if h : c ∈ O then ⟨c, h⟩ else 1)
  obtain ⟨I', s', v_eq, φ_eq, φ_mem⟩ := s.exists_add_two_primes (O := O) hm hUO
    (fun _ ↦ cyclotomicCharMod_eq_one_of_mem_ker_torsionAction) x
  refine ⟨O, I', s', Set.range_subset_iff.2 fun i ↦ ⟨.inl i, v_eq i⟩, ?_⟩
  -- An `ℓ`-th root `y` of a `q`-unit that the Frobenius elements of `s'` fix is fixed by `O`: its
  -- stabiliser `F` is open and contains `U`, `γ` and `O ⊓ ker κ`.
  have fixed (y : DiscreteUnits Ω) (hy : ℓ • y ∈ fixedSUnits q O)
      (h_frob : ∀ i, unitsRep (s'.φ i) y = y) (g : O) : unitsRep g.1 y = y := by
    let F := MulAction.stabilizer Gal(Ω/K) y.toMul
    have hUF : D.subgroup.1.1 ≤ F := s.le_stabilizer h_detect hm hUO hy fun i ↦ by
      rw [← φ_eq i, h_frob]
    have hxF (j : Bool) : (x j).1 ∈ F :=
      (F.mul_mem_cancel_right (h_frob (.inr j))).1 (hUF (φ_mem j))
    have h_ker : (κ.domRestrict O.1.1).ker ≤ F.subgroupOf O.1.1 := by
      refine fun g hg ↦ (hU g hg).elim (fun hgU ↦ hUF hgU) fun hgc ↦ ?_
      -- `g c ∈ U` forces `c ∈ O`, so `c = x false ∈ F`.
      have hcO : c ∈ O := (mul_mem_cancel_left g.2).1 (hUO hgc)
      exact (F.mul_mem_cancel_right (by simpa [x, hcO] using hxF false)).1 (hUF hgc)
    exact hγ _ h_ker (isOpen_mono hUF D.subgroup.1.2).preimage_val (hxF true) g
  -- `M[ℓ]` is finite, killed by `ℓ`, fixed by `O`, and `ρ 1 - 0` is injective on it.
  have hV : (M.torsion ℓ).FiniteKilledFixedInj ℓ O 1 0 :=
    ⟨inferInstance, fun a ↦ Subtype.ext a.2, trivialOn_ker_torsionAction, by simp [Injective]⟩
  -- Higman's criterion holds because the index of `O` is prime to `ℓ`.
  obtain ⟨h_few, -⟩ := s'.card_trivialised_of_isHigmanProjective hV
    (hV.isHigmanProjective_of_coprime (coprime_index_ker_torsionAction h_card))
    fun y hy h_frob g ↦ by
      simp only [map_one, Module.End.one_apply, zero_smul, sub_zero]
      exact fixed y hy h_frob g
  -- The family `s'` has `#ι + 2` primes and the bound has one further factor `#M[ℓ]`.
  simpa using h_few

end Procyclic

end RelationSetting

end New

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.RelationSetting.exists_hasFewCocycles_torsion_oai := @GRHReadable.New.RelationSetting.exists_hasFewCocycles_torsion_oai
