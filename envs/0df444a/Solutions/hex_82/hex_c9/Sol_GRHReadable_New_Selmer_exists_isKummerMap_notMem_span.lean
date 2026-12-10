-- Prove2me | solution 1 for GRHReadable.New.Selmer.exists_isKummerMap_notMem_span
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:55:51.720147+00:00
-- url     : https://prove2.me/submissions/8d4ef7e6-630c-4aae-b379-d777ecdfeaf9

import Mathlib
import Definitions.hex_24.hex_28.Def_GRHReadableT128
import Definitions.hex_f3.hex_80.Def_GRHReadableT143
import Theorems.hex_55.hex_18.Thm_GRHReadable_New_RelationSetting_exists_hasFewCocycles_torsion
import Theorems.hex_d5.hex_e4.Thm_GRHReadable_New_RelationSetting_exists_splitPlaces_forall_exists_mem_relations

section
-- module Solutions.GRHReadable.Lib.General.Topology
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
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
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer cocycles, N-units, split places and the equivariant S-unit theorem

This file prepares the counting of Selmer groups over a number field `K`. Here `G` is the profinite
Galois group of an algebraically closed field `Ω` over `K`, and finite places of `Ω` are valuation
subrings (`ClosurePlace`), and `B N` is the valuation of `N` at `B`. `New.DiscreteUnits Ω` is `Ωˣ`
written additively, and `New.Z1` are the continuous 1-cocycles.

## Main definitions and results

* `New.IsLargeLevel.sUnits`, `New.IsLargeLevel.fixedSUnits`, `New.IsLargeLevel.fixedSUnitsRep`: the
  `N`-units of `Ω`, those fixed by an open normal subgroup `U`, and the latter as a representation
  of `G ⧸ U`.
* `New.selmerZ1`: cocycles with local conditions.
* `New.IsLargeLevel.SplitPlaces`: a family of distinct primes outside `N`, each with a Frobenius
  element in `U`. Here `N` is adapted to `U`: inertia above primes not dividing `N` lies in `U`, and
  the primes dividing `N` generate the class groups of the number fields between `K` and the fixed
  field of `U`.
* `New.IsLargeLevel.dirichlet_fixedSUnits`: for an open normal subgroup `Q` of `G`, the `N`-units of
  the fixed field of `Q`, times `ℤ`, form a finitely generated group of rank at most the number of
  places of that field above `N` and infinity, and have linearly independent equivariant additive
  maps to `ℝ` indexed by these places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.IsPlaceOver`: the valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.IsFrob`: for a given q, σ stabilises A and σx ≡ x^q modulo the maximal ideal of A for every x
  in A.
* `New.inertiaAbove`: for a set S of primes of K, the union of the inertia groups in Gal(Ω/K) of all
  valuation subrings of Ω over a prime in S.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

namespace New

variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
  (m N : ℕ) [NeZero m] [MulAction G X]
  (I : Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K}
  {B : ClosurePlace} (U : OpenNormalSubgroup G)

open _root_.NeZero _root_.NumberField _root_.Pointwise _root_.MulSemiringAction _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.QuotientGroup

/-! ### Inertia, places above `N` and cocycles -/

/-- A continuous 1-cocycle that vanishes on the inertia group and at a Frobenius element of a
place `B` above the prime `v`, whose residue field has `v.q` elements, vanishes on the
decomposition group of `B`. -/
lemma DiscreteModule.Z1.eq_zero_on_decompGroup {M : DiscreteModule R G} (x : Z1 M.ρ)
    {v : FinPlace K} {B : ClosurePlace} {φ : G} (h : IsPlaceOver B v) (hφ : IsFrob B v.q φ)
    (h_ine : ∀ g ∈ inertiaGroup G B, x.val g = 0) (h_frob : x.val φ = 0) :
    ∀ g ∈ decompGroup G B, x.val g = 0 := by
  obtain ⟨hx_cont, hx_mul⟩ := x.property
  -- the zeros of `x` form an open subgroup that contains inertia and `φ`
  exact h.decompGroup_le (U := cocycleKer M.ρ hx_mul) hφ
    (hx_cont.isOpen_preimage {0} (isOpen_discrete {0})) h_ine h_frob

/-! ### Selmer cocycles, `N`-units and split places -/

end New

/-!
## Places above N and infinity and the equivariant unit theorem

For an open normal subgroup `Q` of `G`, `New.IsLargeLevel.fixedSUnits N Q` is the group of `N`-units
of `Ω` fixed by `Q`, written additively, with its action of `G ⧸ Q`. The unit theorem is stated for
its product with `ℤ`: this summand shifts all the logarithms at infinity at once and makes up for
the `- 1` in Dirichlet's rank.
-/

section EquivariantUnits

open _root_.Quot _root_.NumberField _root_.Pointwise _root_.MulAction _root_.NumberField.InfinitePlace _root_.Units _root_.NumberField.Units _root_.GRHReadable.Matrix _root_.Matrix _root_.NeZero _root_.GRHReadable.Function _root_.Function _root_.Module _root_.Matrix.Module _root_.LinearMap _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

namespace New

variable (G : Type)
  {K : Type} [Group G] [TopologicalSpace G] [Field K] [NumberField K] (N : ℕ) [NeZero N]

variable [Algebra K Ω] [MulSemiringAction G Ω] [IsProGalois G K Ω]

/-- Let the profinite group `G` act on `Ω` as the Galois group of `Ω` over the number field `K`,
let `N ≠ 0`, and let the valuation subring `A v` of `Ω` lie over `v` for each prime `v` of `K`.
Lift each prime `v` dividing `N` to `A v`, and each infinite place of `K` to a chosen infinite
place of `Ω` over it. The lifts lie in `PlaceAboveLevel N`: the valuation subrings of `Ω` in which
`N` has valuation below one, together with the infinite places of `Ω`. Then sending a place of `K`
above `N` or infinity to the orbit of its lift is a bijection onto the `G`-orbits of
`PlaceAboveLevel N`. -/
lemma PlaceAboveLevel.bijective_orbits (G : Type) {K : Type} [Group G] [TopologicalSpace G]
    [Field K] [NumberField K] (N : ℕ) [NeZero N] [Algebra K Ω] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] {A : FinPlace K → ClosurePlace}
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v) :
    let liftFinite (v : {v : FinPlace K | (N : 𝓞 K) ∈ v.asIdeal}) :
        {B : ClosurePlace // B.valuation N < 1} :=
      ⟨A v, (hA v).valuation_natCast_lt_one_iff.mpr v.property⟩
    let liftInfinite : InfinitePlace K → InfinitePlace Ω := surjInv comap_surjective
    Bijective
      (Quotient.mk (orbitRel G (PlaceAboveLevel N)) ∘ Sum.map liftFinite liftInfinite) := by
  intro liftFinite liftInfinite
  have comap_lift (w : InfinitePlace K) : (liftInfinite w).comap (algebraMap K Ω) = w :=
    surjInv_eq comap_surjective w
  constructor
  · -- Injectivity: two places of `Ω` in one orbit lie over the same place of `K`.
    rintro (v | v) (w | w) h_eq
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      have h_smul : g • A w = A v := congrArg Subtype.val (Sum.inl.inj hg)
      have h_over : IsPlaceOver (A v) (w : FinPlace K) := by
        rw [← h_smul]
        exact (hA w).smul g
      exact congrArg Sum.inl (Subtype.ext ((hA v).unique h_over))
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      cases hg
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      cases hg
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      have h_smul : MulSemiringAction.toAlgEquiv K Ω g • liftInfinite w = liftInfinite v :=
        Sum.inr.inj hg
      have h_under :
          (liftInfinite w).comap (algebraMap K Ω) = (liftInfinite v).comap (algebraMap K Ω) :=
        InfinitePlace.mem_orbit_iff.1 ⟨MulSemiringAction.toAlgEquiv K Ω g, h_smul⟩
      rw [comap_lift, comap_lift] at h_under
      rw [h_under]
  · -- Surjectivity: `G` is transitive on the places of `Ω` over a given place of `K`.
    rintro ⟨⟨B, hB⟩ | u⟩
    · obtain ⟨v, hv⟩ : ∃ v : FinPlace K, IsPlaceOver B v :=
        exists_isPlaceOver_of_val_ne_one K out hB.ne
      obtain ⟨g, hg⟩ : ∃ g : G, g • B = A v := hv.exists_smul G (hA v)
      exact ⟨.inl ⟨v, hv.valuation_natCast_lt_one_iff.1 hB⟩,
        sound ⟨g, congrArg Sum.inl (Subtype.ext hg)⟩⟩
    · let w : InfinitePlace K := u.comap (algebraMap K Ω)
      obtain ⟨g, hg⟩ : ∃ g : G, MulSemiringAction.toAlgAut G K Ω g • u = liftInfinite w :=
        (toAlgAut_surjective G).exists.1 (mem_orbit_iff.2 (comap_lift w).symm)
      exact ⟨.inr w, sound ⟨g, congrArg Sum.inr hg⟩⟩

end New

end EquivariantUnits

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteModule.trivialisedCocycles end GRHReadable.New.DiscreteModule.trivialisedCocycles
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trivialised cocycles and power residue relations at split primes

Let `G` act on a discrete module `V`. A trivialised cocycle is a pair `(f, z)` of a continuous map
`z : G → V` vanishing on `I` and a map `f : X → V` with `g • f x = f (g • x) + z g`; when `X` is
nonempty, `z` is then a cocycle. At split primes off `N`, the values of such cocycles on tame
generators `γ i` of inertia satisfy linear relations.

## Main definitions and results

* `New.DiscreteModule.trivialisedCocycles`: pairs `(f, z)` of a continuous `z : G → V` vanishing on
  `I` and `f : X → V` with `g • f x = f (g • x) + z g`; so `z` is the coboundary of `f x` on the
  stabiliser of `x`.
* `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps`,
  `New.DiscreteModule.trivialisedCocycles.corestrict_mem`: such pairs are built from data at one
  point per orbit, and by corestriction.
* `New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`: the bound `(#V) ^ k` for
  the number of such pairs (`New.DiscreteModule.HasFewCocycles`) passes from the ends of a short
  exact sequence to the middle term.
* `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` (as one conjunction,
  `power_residue_reciprocity`): the `m`-th power residue symbols of the `N`-units of the field of
  `U` give linear relations among these values when `V` is trivial on `U`. If the field of `U` is
  totally complex, solutions of the relations give such cocycles.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of `G`; `New.DiscreteModule.restrictTo` restricts the action to a subgroup.
* `New.Z1`: the `R`-module of continuous 1-cocycles of `ρ`, that is, of continuous maps
  `f : G → M` with `f (g * h) = f g + ρ g (f h)`.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`. The subgroup `U` fixes the `m`-th roots of
  unity, and `m` divides `N`.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U; `fixedSUnitsRep` is the
  action of G / U on them.
* `New.IsTameGeneratorFor`: γ lies in the inertia group of A, and γy/y is the root of unity
  `New.rootPowHom Ω m 1` for some m-th root y of some uniformiser π of K for A.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

/-! ## Cocycles trivialised at places and corestriction -/

section TrivialisedCocycles

open _root_.GRHReadable.Function _root_.Function _root_.QuotientGroup _root_.MulAction _root_.Quotient _root_.QuotientGroup.Quotient _root_.MulAction.Quotient _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.AddSubgroup _root_.AddSubgroup

namespace New.DiscreteModule

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) {A B C : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom C}

variable {X I V} in
/-- Membership in `New.DiscreteModule.trivialisedCocycles`, written out. -/
lemma mem_trivialisedCocycles {f : X → V} {z : G → V} :
    (f, z) ∈ V.trivialisedCocycles X I ↔
      Continuous z ∧ (∀ (g : G) (x : X), V.ρ g (f x) = f (g • x) + z g) ∧ ∀ g ∈ I, z g = 0 :=
  Iff.rfl

namespace trivialisedCocycles

variable {X I V} {k : ℕ}

/-- Let the points `x i` represent the orbits of `G` on `X`, and let `z` be a cocycle that vanishes
on `I`. If `m i` trivialises `z` on the stabiliser of `x i` for each `i`, then `z` has a
trivialisation `f` on all of `X` with `f (x i) = m i`. -/
lemma exists_mem_of_orbit_reps {κ : Sort*} {x : κ → X}
    (hx : Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z : G → V} (hz : z ∈ Z1 V.ρ)
    (hI : ∀ g ∈ I, z g = 0) (m : κ → V)
    (h_stab : ∀ (i : κ) (g : G), g • x i = x i → z g = V.ρ g (m i) - m i) :
    ∃ f : X → V, (f, z) ∈ V.trivialisedCocycles X I ∧ ∀ i : κ, f (x i) = m i := by
  -- Write each point as `y = s y • x (i y)` and transport: `f y = s y • m (i y) - z (s y)`.
  obtain ⟨hz_cont, hz_cocycle⟩ : Continuous z ∧ ∀ g h : G, z (g * h) = z g + V.ρ g (z h) := hz
  have index_unique (i j : κ) (g : G) (hg : g • x j = x i) : i = j := hx.injective (sound ⟨g, hg⟩)
  have exists_rep (y : X) : ∃ i : κ, ∃ g : G, g • x i = y :=
    (hx.surjective ⟦y⟧).imp fun i hi ↦ Quotient.exact hi.symm
  -- The value `a • m j - z a` depends only on the point `a • x j`.
  have h_well (j : κ) (a b : G) (hab : a • x j = b • x j) :
      V.ρ a (m j) - z a = V.ρ b (m j) - z b := by
    have h_fixes : (b⁻¹ * a) • x j = x j := by rw [mul_smul, hab, inv_smul_smul]
    have h_cocycle : z a = z b + V.ρ b (z (b⁻¹ * a)) := by rw [← hz_cocycle, mul_inv_cancel_left]
    rw [h_cocycle, h_stab j _ h_fixes, map_sub, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel_left]
    abel
  obtain ⟨i, s, hs⟩ : ∃ (i : X → κ) (s : X → G), ∀ y : X, s y • x (i y) = y := by
    simpa only [Classical.skolem] using exists_rep
  refine ⟨fun y ↦ V.ρ (s y) (m (i y)) - z (s y),
    mem_trivialisedCocycles.mpr ⟨hz_cont, fun g y ↦ ?_, hI⟩, fun j ↦ ?_⟩
  · have h_point : (g * s y) • x (i y) = g • y := by rw [mul_smul, hs]
    have h_index : i (g • y) = i y := index_unique _ _ ((s (g • y))⁻¹ * (g * s y)) <| by
      rw [mul_smul, h_point, inv_smul_eq_iff, hs]
    have h_same_point : s (g • y) • x (i y) = (g * s y) • x (i y) := by rw [h_point, ← h_index, hs]
    have h_value : V.ρ (s (g • y)) (m (i y)) - z (s (g • y)) =
        V.ρ (g * s y) (m (i y)) - z (g * s y) := h_well (i y) _ _ h_same_point
    simp only [h_index, h_value, hz_cocycle, map_mul, map_sub, Module.End.mul_apply]
    abel
  · have h_index : j = i (x j) := index_unique _ _ (s (x j)) (hs _)
    have h_fix : s (x j) • x j = x j := by simpa only [← h_index] using hs (x j)
    simp only [← h_index, h_stab j _ h_fix, sub_sub_cancel]

end trivialisedCocycles

end New.DiscreteModule

end TrivialisedCocycles

/-!
## Power residue relations among values on inertia at split primes

Fix primes `s.v i` off `N` with places `s.valuationSubring i` of `Ω`, Frobenii `s.φ i` in the open
normal subgroup `U` of `G = Gal(Ω/K)`, and tame generators `γ i` of inertia at
`s.valuationSubring i`. We describe the values `z (γ i)` of cocycles `z` that are trivialised above
`N` and infinity and vanish on the inertia `I` at all other primes off `N`.

`New.DiscreteUnits Ω` is `Ωˣ` written additively (as the discrete module `unitsModule G`;
`(unitsModule G).H0` is its `G`-invariants, and `ofBase` maps the units of the fixed field onto
them), so `m • r = y` means `r ^ m = y`, `unitsRep g r - r` is `g r / r`, and `New.rootPowHom Ω m a`
is `ζ ^ a` for a fixed primitive `m`-th root of unity `ζ`, and `cyclotomicCharMod Ω m g` is the
`c : ZMod m` with `g ζ = ζ ^ c`.
-/

namespace New

variable {G K R : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {m N : ℕ} [NeZero m]
  {ι : Type} {U : OpenNormalSubgroup G} {A : ClosurePlace} {v : FinPlace K}
  {V : DiscreteModule R G} [Module (ZMod m) V]
  {I : Set G} (s : IsLargeLevel.SplitPlaces m N I U ι)

open _root_.NumberField _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.DiscreteModule.trivialisedCocycles _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.ZModModule

attribute [local instance low] Fintype.ofFinite

omit [IsProGalois G K Ω] in
/-- Let `G` act on `Ω` as the Galois group of `Ω` over a field `L`. An element `g` of `G` that fixes
an infinite place `u` of `Ω` is `1` or a complex conjugation. -/
lemma eq_one_or_isComplexConj {L : Type} [Field L] [Algebra L Ω] [hG : IsProGalois G L Ω]
    {g : G} {u : InfinitePlace Ω} (h_smul : MulSemiringAction.toAlgAut G ℚ Ω g • u = u) :
    g = 1 ∨ IsComplexConj g := by
  -- `g` fixes the embedding that defines `u`, or conjugates it
  have h_stab : MulSemiringAction.toAlgAut G ℚ Ω g ∈
      MulAction.stabilizer Gal(Ω/ℚ) (InfinitePlace.mk u.embedding) := by
    rwa [MulAction.mem_stabilizer_iff, u.mk_embedding]
  obtain h_fix | h_conj := (mem_stabilizer_mk_iff u.embedding _).mp h_stab
  · -- `g` acts trivially on `Ω`, and the action is faithful
    exact .inl (hG.faithful.eq_of_smul_eq_smul (by simpa [AlgEquiv.ext_iff] using h_fix))
  · exact .inr ⟨u.embedding, h_conj.eq⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerRelations
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes and their number (Greenberg–Wiles)

Relations are families of additive maps `n i` on `M` such that `∑ i, n i (x (γ i)) = 0` for all
Selmer cocycles `x`, with `γ i` elements at auxiliary split primes. They take the place of the dual
Selmer group.

* `New.selmerZ1.card_mul_pow_le`: a bound for trivialised cocycles gives a bound for Selmer
  cocycles.
* `New.selmerZ1.exists_splitPlaces_frob_mem_coset`, `New.selmerZ1.exists_three_values`: split primes
  with Frobenius elements in given cosets, and trivialised cocycles with given values at them.
* `New.selmerZ1.card_relations_ge`: a lower bound for the number of relations.

Notions from other files:
* `New.DiscreteUnits`: The multiplicative group Ω^×, written additively. Here Ω is an algebraic
  closure of ℚ that contains each `EmbeddedNumberField` K, and a `ClosurePlace` is a finite place of
  Ω.
* `New.unitsRep`: the ℤ-linear representation of `G` on Ω^× (written additively) coming from the
  action of `G` on the field Ω by ring automorphisms.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U: the N-units of Ω that are
  fixed by U.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`: distinct primes `s.v i` not dividing `N`,
  each with a Frobenius element `s.φ i` in `U`, where `U` fixes the `m`-th roots of unity and
  `m ∣ N`. The set `I` is the union of the inertia groups over the other primes not dividing `N`.
* `New.DiscreteModule.trivialisedCocycles`: pairs of f : X → V and continuous z : G → V vanishing on
  I, with g f(g⁻¹x) = f(x) + z(g) for all g, x. Here X is `New.PlaceAboveLevel q`, the places of Ω
  above q and infinity.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

namespace New.selmerZ1

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.New.IsLargeLevel _root_.Submodule _root_.Filter _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Pi _root_.Finset.Pi _root_.NeZero
variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {S : Finset (FinPlace K)} {A : FinPlace K → ClosurePlace}

/-- Let `N` lie in every prime of `S`, let `A v` lie over `v`, let complex conjugations act
trivially on `M`, and let `y` be a Selmer cocycle (`selmerZ1`) that may ramify at the split primes
of `s` and is, for each prime `v` dividing `N`, the coboundary of `a v` on the decomposition group
of `A v`. Then `y` vanishes on the set `I` of `s` and is trivialised above `N` and infinity by a map
with the values `a w` at the chosen places over the primes dividing `N` and the infinite places
`w`. -/
lemma exists_trivialisation_of_mem (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    {L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M)}
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m N : ℕ} [NeZero m] [NeZero N]
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)} {ι : Type} (s : SplitPlaces m N I U ι)
    (hT : ∀ v ∈ S, ↑N ∈ v.1) {y : Gal(Ω/K) → M} (hy : y ∈ selmerZ1 M S A L (range s.v))
    (a : {v : FinPlace K | (N : 𝓞 K) ∈ v.1} ⊕ InfinitePlace K → M)
    (h_dec : ∀ (v : FinPlace K) (hv : ↑N ∈ v.1), ∀ g ∈ decompGroup Gal(Ω/K) (A v),
      y g = M.ρ g (a (.inl ⟨v, hv⟩)) - a (.inl ⟨v, hv⟩)) :
    ∃ f : PlaceAboveLevel N → M, (f, y) ∈ M.trivialisedCocycles (PlaceAboveLevel N) I ∧
      ∀ i : ↑{v : FinPlace K | ↑N ∈ v.asIdeal} ⊕ InfinitePlace K, f (Sum.map
        (fun v : {v : FinPlace K | (N : 𝓞 K) ∈ v.1} ↦
          ⟨A v, (hA v).valuation_natCast_lt_one_iff.mpr v.2⟩)
        (surjInv (comap_surjective (k := K))) i) = a i := by
  obtain ⟨⟨h_coc, h_unr⟩, -, h_real⟩ := hy
  refine trivialisedCocycles.exists_mem_of_orbit_reps (PlaceAboveLevel.bijective_orbits _ N hA)
    h_coc (I := I) (fun g hg ↦ ?_) a ?_
  · obtain ⟨v, hv⟩ := (s.mem_inertia_iff g).1 hg
    exact h_unr g ⟨v, by grind⟩
  rintro (⟨v, hv⟩ | w) g h_fix
  · exact h_dec v hv g (congrArg Subtype.val (Sum.inl.inj h_fix))
  -- The stabiliser of an infinite place holds only `1` and a complex conjugation.
  rcases eq_one_or_isComplexConj (Sum.inr.inj h_fix) with rfl | hc
  · have h_one : y 1 = 0 := by simpa using h_coc.2 1 1
    simp [h_one]
  · have h_conj : y g = 0 := h_real g hc
    simp [h_conj, hcM hc]

/-- Selmer cocycles against trivialised cocycles. Let the discrete module `M` be unramified outside
`S`, let complex conjugations act trivially on it, let `A v` lie over `v`, and let `L v` contain
the local coboundaries for `v ∈ S`. If `N` lies in every prime of `S` and there are at most `#M ^ k`
cocycles that vanish on `I` and are trivialised above `N` and infinity, then the number of Selmer
cocycles that may ramify at the split primes of `s`, times `#M ^ (#S + #(infinite places of K))`,
is at most `#M ^ k * ∏ v ∈ S, #Z_v`. Here `M` is finite, `Z_v` is the group of the local cocycles in
`L v`, and the Selmer cocycles (`selmerZ1`) are those in `L v` at `v ∈ S` that vanish at complex
conjugations and on inertia outside `S` and the split primes.

It replaces part of the Greenberg–Wiles formula: an upper bound on Selmer cocycles only, with no
dual Selmer group. -/
theorem card_mul_pow_le (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] [Finite M]
    {k N : ℕ} {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {ι : Type} [NeZero N] (s : SplitPlaces m N I U ι)
    (hk : M.HasFewCocycles (PlaceAboveLevel N) I k) (hT : ∀ v ∈ S, ↑N ∈ v.1) :
    Nat.card (selmerZ1 M S A L (range s.v)) * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card M ^ k *
        ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ) := by
  -- Let `T` be the primes dividing `N`. A Selmer cocycle `y` with a vector `a w` for each place `w`
  -- in `T` or at infinity is sent by `F` to local data of `y - coboundaryMap M.ρ (a v)`, `v ∈ T`.
  -- The kernel of `F` embeds in the trivialised cocycles, and the quotient by it in the target of
  -- `F`.
  let Y : Submodule R (Gal(Ω/K) → M) := selmerZ1 M S A L (range s.v)
  let J (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (A v) → M) :=
    L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ
  let T : Set (FinPlace K) := {v : FinPlace K | ↑N ∈ v.1}
  have : Finite T := finite_natCast_mem N
  obtain ⟨h_pos, h_few⟩ := hk
  have : Finite (M.trivialisedCocycles (PlaceAboveLevel N) I) := (Nat.card_pos_iff.1 h_pos).2
  choose frob h_frob using fun v : FinPlace K ↦ (hA v).exists_isFrob Gal(Ω/K)
  have h_coc (y : Y) : y.1 ∈ Z1 M.ρ := y.2.1.1
  have h_loc (y : Y) (v : FinPlace K) (hv : v ∈ S) :
      (fun g : decompGroup Gal(Ω/K) (A v) ↦ y.1 g) ∈ J v :=
    ⟨y.2.2.1 v hv, (h_coc y).1.comp continuous_subtype_val, fun g h ↦ (h_coc y).2 g h⟩
  have h_cob (v : FinPlace K) (hv : v ∈ S) (a : M) :
      coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ a ∈ J v :=
    ⟨hL v hv ⟨a, rfl⟩, ((M.restrictTo _).coboundary a).2⟩
  have h_unr (y : Y) : ∀ g ∈ inertiaAbove (S ∪ range s.v)ᶜ, y.1 g = 0 := y.2.1.2
  -- The local data: the restriction in `J v` for `v ∈ S`, the value at a Frobenius for `v ∈ T \ S`.
  let F : Y × (T ⊕ InfinitePlace K → M) →+ (∀ v : S, J v) × (↥(T \ S) → M) :=
    .mk' (fun (y, a) ↦
      (fun ⟨v, hv⟩ ↦ ⟨_, sub_mem (h_loc y v hv) (h_cob v hv (a (.inl ⟨v, hT v hv⟩)))⟩,
        fun v ↦ (y - coboundaryMap M.ρ (a (.inl ⟨v, v.2.1⟩))) (frob v)))
      fun p p' ↦ by ext <;> simp [add_sub_add_comm]
  -- In the kernel, `y` is the coboundary of `a v` on the decomposition group at each `v ∈ T`.
  have h_dec (y : Y) (a : T ⊕ InfinitePlace K → M) (h : F (y, a) = 0) (v : FinPlace K)
      (hv : v ∈ T) (g : Gal(Ω/K)) (hg : g ∈ decompGroup Gal(Ω/K) (A v)) :
      y.1 g = M.ρ g (a (.inl ⟨v, hv⟩)) - a (.inl ⟨v, hv⟩) := by
    rw [← sub_eq_zero]
    by_cases hS : v ∈ S
    · exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨v, hS⟩)) ⟨g, hg⟩
    -- Off `S`, the difference is a cocycle that vanishes on inertia and at the Frobenius `frob v`.
    let z : Z1 M.ρ := ⟨y, h_coc y⟩ - M.coboundary (a (.inl ⟨v, hv⟩))
    have hz_frob : z.1 (frob v) = 0 := congrFun (congrArg Prod.snd h) ⟨v, hv, hS⟩
    have hz_inertia : ∀ τ ∈ inertiaGroup Gal(Ω/K) (A v), z.1 τ = 0 := by
      intro τ hτ
      have h_not : v ∉ ↑S ∪ range s.v := by
        clear h
        grind [s.level_notMem]
      have hy_τ : y.1 τ = 0 := h_unr y τ ⟨v, h_not, A v, hA v, hτ⟩
      simp [z, hy_τ, hu τ ⟨v, hS, A v, hA v, hτ⟩]
    exact Z1.eq_zero_on_decompGroup z (hA v) (h_frob v) hz_inertia hz_frob g hg
  -- So the vectors `a w` extend to a trivialisation of `y` at all places of `Ω` above them.
  choose f hf h_val using fun x : F.ker ↦
    exists_trivialisation_of_mem hA hcM s hT x.1.1.2 x.1.2 (h_dec x.1.1 x.1.2 x.2)
  -- The trivialisation determines `y` and all the vectors `a w`.
  have h_inj : Injective fun x : F.ker ↦
      (⟨(f x, x.1.1.1), hf x⟩ : M.trivialisedCocycles (PlaceAboveLevel N) I) := by
    intro x x' h
    obtain ⟨h_f, h_y⟩ : f x = f x' ∧ x.1.1.1 = x'.1.1.1 := Prod.mk.inj (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (Subtype.ext h_y) (funext fun i ↦ by rw [← h_val, h_f, h_val]))
  have h_ker : Nat.card F.ker ≤ Nat.card M ^ k :=
    (Nat.card_le_card_of_injective _ h_inj).trans h_few
  have : ∀ v : FinPlace K, Finite (J v) := fun v ↦
    .inter_of_right (((hA v).isLocalGalois_and_residueCard_eq_and_isUniformiser _).1.finite_Z1
      (M.restrictTo _)) _
  have h_index : F.ker.index ≤ Nat.card ((∀ v : S, J v) × (↥(T \ S) → M)) :=
    (AddSubgroup.index_ker F).trans_le F.range.card_le_card_addGroup
  have h_count : Nat.card (Y × (T ⊕ InfinitePlace K → M)) ≤
      Nat.card M ^ k * Nat.card ((∀ v : S, J v) × (↥(T \ S) → M)) :=
    F.ker.card_mul_index.ge.trans (mul_le_mul' h_ker h_index)
  -- As `#T = #(T \ S) + #S`, the factor `#M ^ #(T \ S)` cancels from both sides.
  have h_split : (T \ ↑S).ncard + #S = T.ncard := by
    simpa using ncard_sdiff_add_ncard_of_subset (t := T) hT
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Nat.card_pos (α := M)) (T \ ↑S).ncard)
  calc
    _ = Nat.card Y * Nat.card M ^ (T.ncard + card (InfinitePlace K)) := by rw [← h_split]; ring
    _ ≤ Nat.card M ^ k * ((∏ v ∈ S, Nat.card (J v)) * Nat.card M ^ (T \ ↑S).ncard) := by
      simpa [Nat.card_fun, Nat.card_pi, ← S.prod_attach] using h_count
    _ = _ := by ring

end New.selmerZ1
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.Relations
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes

Let `M` be a discrete Galois module with local conditions at a finite set `S` of primes; `Z(P)`
(`cocycles P`) is the group of cocycles allowed at each prime of `S`, zero at complex conjugations,
unramified outside `S ∪ P`. A relation is a function on an open normal subgroup `U` with values in
the dual of `M` that has the properties of the restriction of a dual cocycle, among them the
reciprocity law at primes that are split for `U`. The module of relations takes the place of the
dual Selmer group: at a split prime where the relation `y` is unramified, `y(φ)(z(γ))` is the local
pairing of `y` with a cocycle `z`.

* `New.SplitPrime`, `New.RelationSetting`: split primes, and the module with its local conditions.
* `New.RelationSetting.relations`: the relations off a finite set `T`; there are finitely many if
  `M` is finite.
* `New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations`: one family of split primes
  gives relations at all split primes.
* `New.RelationSetting.exists_card_cocycles_le`: a lower bound for the number of relations.

Notions from other files:
* `New.IsLargeLevel.SplitPlaces`: a family `s` of distinct primes `s.v i` prime to a level `q`, with
  Frobenius elements `s.φ i` in `U` at places `s.valuationSubring i` above `s.v i`; inertia at the
  primes prime to `q` lies in `U`, and `I` is the union of the inertia groups above those primes not
  in the family. Its property `FrobeniiDetectRoots` says that an `m`-th root of a `q`-unit of the
  field of `U` that all `s.φ i` fix is fixed by `U`.
* `New.IsLargeLevel.fixedSUnits q U`: the `q`-units of the field of `U`; `New.unitsRep` is the
  Galois action on `Ωˣ`, written additively.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `m`.

## Relation to the literature

Part of a known result: Greenberg–Wiles formula, as a lower bound for the dual side. See
`Lib.ClassField.GreenbergWiles.CocycleCounts`. Source: Darmon, Diamond, Taylor, Fermat's Last
Theorem, Theorem 2.19; the case that is used is proved here.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.commutatorElement

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

namespace RelationSetting

variable {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

lemma cocycles_mono : Monotone D.cocycles := fun _ _ hP _ ⟨⟨hz_cocycle, hz_unram⟩, hz_local⟩ ↦
  ⟨⟨hz_cocycle, fun τ ⟨v, hv, hτ⟩ ↦
    hz_unram τ ⟨v, fun h ↦ hv (Set.union_subset_union_right _ hP h), hτ⟩⟩, hz_local⟩

lemma avoids_one : D.Avoids 1 :=
  have h_one (v : FinPlace K) : ((1 : ℕ) : 𝓞 K) ∉ v.asIdeal := by
    simpa using (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top
  ⟨m.coprime_one_right, fun v _ ↦ h_one v, fun v hv ↦ absurd hv (h_one v)⟩

end RelationSetting

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.RelationsModL
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- The image of a finite abelian group has no more points killed by `ℓ` than the group. -/
lemma card_torsionBy_le_of_surjective {Y B : Type} [AddCommGroup Y] [AddCommGroup B] [Finite Y]
    (ℓ : ℕ) {p : Y →+ B} (hp : Surjective p) :
    Nat.card (Submodule.torsionBy ℕ B ℓ) ≤ Nat.card (Submodule.torsionBy ℕ Y ℓ) := by
  have : Finite B := .of_surjective p hp
  let mulY : Y →+ Y := ℓ • .id Y
  let mulB : B →+ B := ℓ • .id B
  have h_map : mulY.range.map p = mulB.range := by
    ext b
    simp [mulY, mulB, hp.exists]
  calc Nat.card mulB.ker = mulB.range.index := AddSubgroup.index_range.symm
    _ ≤ mulY.range.index := Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
      (by simpa only [h_map] using mulY.range.index_map_dvd hp)
    _ = Nat.card mulY.ker := AddSubgroup.index_range

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

/-- Two characters of `M` that are congruent modulo `ℓ` agree on the points killed by `ℓ`. -/
lemma apply_eq_of_mkQ_eq {ℓ : ℕ} {χ χ' : CharacterModule M}
    (h_mk : (Submodule.Quotient.mk χ : QuotSMulTop (ℓ : R) (CharacterModule M)) =
      Submodule.Quotient.mk χ') {a : M} (ha : ℓ • a = 0) : χ a = χ' a := by
  -- The difference `χ - χ'` lies in `ℓ • M*`, so it is `ℓ • η` for some character `η`.
  obtain ⟨η, -, hη⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ((Submodule.Quotient.eq _).1 h_mk)
  have h_val : η ((ℓ : R) • a) = χ a - χ' a := DFunLike.congr_fun hη a
  rwa [Nat.cast_smul_eq_nsmul, ha, map_zero, eq_comm, sub_eq_zero] at h_val

/-- In the relation setting `D` with `M` finite, let `P` be a finite set of finite places, and let
`γ` and `φ` be families of Galois elements indexed by `ι`. Let `D.cocycles P` be the cocycles
allowed at `S`, vanishing at complex conjugations and unramified outside `S ∪ P`. Suppose every
family `ν` of characters of `M` that kills the families `i ↦ z (γ i)` for all `z` in `D.cocycles P`
is the family of values at the `φ i` of a relation off `T` (an element of `D.relations T`). Then
`#M[ℓ] ^ #ι` is at most the number of reductions modulo `ℓ` of the relations off `T` (with values in
`M* / ℓ M*`), times the number of cocycles in `D.cocycles P` killed by `ℓ`. -/
lemma pow_le_card_reductions_mul [Finite M] (ℓ : ℕ) {ι : Type} [Fintype ι]
    {φ γ : ι → Gal(Ω/K)} {P : Set (FinPlace K)} (hP : P.Finite) {T : Finset (FinPlace K)}
    (h_forms : ∀ ν : ι → CharacterModule M, (∀ z ∈ D.cocycles P, ∑ i : ι, ν i (z (γ i)) = 0) →
      ∃ y ∈ D.relations T, ∀ i : ι, y (φ i) = ν i) :
    Nat.card {a : M // ℓ • a = 0} ^ card ι ≤
      Nat.card (D.reductions ℓ T) * Nat.card (Submodule.torsionBy ℕ (D.cocycles P) ℓ) := by
  classical
  -- Let `B ⊆ M ^ ι` be the group of the families of values at the `γ i`. A character of `M[ℓ] ^ ι`
  -- that kills `B[ℓ]` extends to a character of `M ^ ι` that kills `B`, so it comes from a
  -- relation, whose reduction determines it.
  have : Finite (D.cocycles P) :=
    (selmerZ1.finite_unramified_cocycles M (D.localPrimes.finite_toSet.union hP)).subset inf_le_left
  let values : D.cocycles P →+ ι → M := .mk' (fun z i ↦ z.1 (γ i)) fun _ _ ↦ rfl
  -- `X = M[ℓ] ^ ι` maps by `f` to `M ^ ι / B`, with kernel `B[ℓ]`.
  let X : AddSubgroup (ι → M) := (ℓ • AddMonoidHom.id (ι → M)).ker
  let f : X →+ (ι → M) ⧸ values.range := (QuotientAddGroup.mk' _).comp X.subtype
  have h_rel (χ : X ⧸ f.ker →+ QZ) : ∃ y ∈ D.relations T, ∀ x : X, ∑ i, y (φ i) (x.1 i) = χ x := by
    obtain ⟨η, hη⟩ : ∃ η : (ι → M) ⧸ values.range →+ QZ, ∀ x : X, η (f x) = χ x :=
      QZ.exists_extend f (χ.comp (QuotientAddGroup.mk' _)) fun x hx ↦ by
        simp [(QuotientAddGroup.eq_zero_iff x).2 hx]
    let ν (i : ι) : M →+ QZ := η.comp ((QuotientAddGroup.mk' _).comp (.single (fun _ ↦ M) i))
    have ν_sum (x : ι → M) : ∑ i, ν i (x i) = η x := by
      conv_rhs => rw [← univ_sum_single x]
      simp [ν]
    have ν_kills (z : Gal(Ω/K) → M) (hz : z ∈ D.cocycles P) : ∑ i, ν i (z (γ i)) = 0 := by
      have h_mem : (fun i ↦ z (γ i)) ∈ values.range := ⟨⟨z, hz⟩, rfl⟩
      rw [ν_sum, (QuotientAddGroup.eq_zero_iff _).2 h_mem]
      exact map_zero η
    obtain ⟨y, hy, y_val⟩ := h_forms ν ν_kills
    refine ⟨y, hy, fun x ↦ ?_⟩
    simp only [y_val]
    exact (ν_sum x).trans (hη x)
  choose y hy y_sum using h_rel
  have h_chars : Nat.card (X ⧸ f.ker →+ QZ) ≤ Nat.card (D.reductions ℓ T) := by
    -- The map from `χ` to the reduction of `y χ` is injective.
    refine Nat.card_le_card_of_injective
      (fun χ ↦ ⟨_, Submodule.mem_map_of_mem (hy χ)⟩) fun χ χ' h ↦ ?_
    ext x
    have h_mk (g : Gal(Ω/K)) : (Submodule.Quotient.mk (y χ g) :
        QuotSMulTop (ℓ : R) (CharacterModule M)) = Submodule.Quotient.mk (y χ' g) :=
      congrFun (Subtype.ext_iff.1 h) g
    have h_sum : ∑ i, y χ (φ i) (x.1 i) = ∑ i, y χ' (φ i) (x.1 i) :=
      sum_congr rfl fun i _ ↦ apply_eq_of_mkQ_eq (h_mk (φ i)) (congrFun x.2 i)
    exact (y_sum χ x).symm.trans (h_sum.trans (y_sum χ' x))
  have h_ker : Nat.card f.ker ≤ Nat.card (Submodule.torsionBy ℕ values.range ℓ) := by
    have h_range (x : f.ker) : (x : X).1 ∈ values.range := (QuotientAddGroup.eq_zero_iff _).1 x.2
    have h_torsion (x : f.ker) : ℓ • (x : X).1 = 0 := (x : X).2
    exact Nat.card_le_card_of_injective (fun x ↦ ⟨⟨_, h_range x⟩, Subtype.ext (h_torsion x)⟩)
      fun x x' h ↦ by simpa only [Subtype.ext_iff] using h
  calc Nat.card {a : M // ℓ • a = 0} ^ card ι
    _ = Nat.card X := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_fun]
      exact Nat.card_congr (Equiv.subtypePiEquivPi.symm.trans
        (Equiv.subtypeEquivRight fun x ↦ by simp [X, funext_iff]))
    _ = Nat.card (X ⧸ f.ker →+ QZ) * Nat.card f.ker := by
      rw [card_hom_QZ, ← f.ker.card_eq_card_quotient_mul_card_addSubgroup]
    _ ≤ Nat.card (D.reductions ℓ T) * Nat.card (Submodule.torsionBy ℕ (D.cocycles P) ℓ) := by
      grw [h_chars, h_ker, card_torsionBy_le_of_surjective ℓ values.rangeRestrict_surjective]

end RelationSetting

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)
  {ℓ : ℕ} [Fact ℓ.Prime]

omit [Fact ℓ.Prime] in
/-- Let `P ⊆ P'` with `P'` finite. A cocycle in `D.cocycles P` killed by `ℓ` takes its values in
`M[ℓ]`, so there are at most as many of them as Selmer cocycles (`selmerZ1`) of `M[ℓ]` for `P'`:
cocycles in the local conditions at `S`, zero at complex conjugations and unramified outside
`S ∪ P'`. -/
lemma card_torsionBy_cocycles_le [Finite M] {P P' : Set (FinPlace K)} (hP : P ⊆ P')
    (hP' : P'.Finite) : Nat.card (Submodule.torsionBy ℕ (D.cocycles P) ℓ) ≤
      Nat.card (selmerZ1 (M.torsion ℓ) D.localPrimes D.place (D.allowedTorsion ℓ) P') := by
  have : Finite (selmerZ1 (M.torsion ℓ) D.localPrimes D.place (D.allowedTorsion ℓ) P') :=
    (selmerZ1.finite_unramified_cocycles _ (D.localPrimes.finite_toSet.union hP')).subset
      inf_le_left
  let lift (z : Submodule.torsionBy ℕ (D.cocycles P) ℓ) (g : Gal(Ω/K)) : M.torsion ℓ :=
    ⟨(z : D.cocycles P).1 g, congrFun (Subtype.ext_iff.1 z.2) g⟩
  have lift_mem (z : Submodule.torsionBy ℕ (D.cocycles P) ℓ) :
      lift z ∈ selmerZ1 (M.torsion ℓ) D.localPrimes D.place (D.allowedTorsion ℓ) P' := by
    obtain ⟨⟨⟨h_cont, h_mul⟩, h_unram⟩, h_loc, h_conj⟩ := D.cocycles_mono hP (z : D.cocycles P).2
    -- As `M[ℓ] → M` is injective, each condition on `lift z` is the same condition on `z`.
    exact ⟨⟨⟨h_cont.subtype_mk _, fun g h ↦ Subtype.ext (h_mul g h)⟩,
      fun g hg ↦ Subtype.ext (h_unram g hg)⟩, h_loc, fun g hg ↦ Subtype.ext (h_conj g hg)⟩
  exact Nat.card_le_card_of_injective (fun z ↦ ⟨lift z, lift_mem z⟩) fun z w h ↦ by
    simpa only [lift, Subtype.ext_iff, funext_iff] using h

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

open _root_.Classical in
/-- Let `κ` be continuous with values in `1 + 4 ℤ_ℓ`. Suppose the local condition at each prime `v`
consists of the functions that vanish on the whole decomposition group if `v` is not above `ℓ`, and
on its intersection with `ker κ` if `v` is above `ℓ`. Then there is at most one allowed local
cocycle with values in `M[ℓ]` if `v` is not above `ℓ`, and at most `#M[ℓ]` if it is, as a cocycle
that vanishes on the kernel of `κ` is determined by one value. -/
lemma card_allowedTorsion_le (hκ : Continuous κ) (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1)
    [Finite M] (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥)
    (v : FinPlace K) :
    Nat.card ↥(D.allowedTorsion ℓ v ⊓
      Z1 ((M.torsion ℓ).restrictTo (decompGroup Gal(Ω/K) (D.place v))).ρ) ≤
      if ↑ℓ ∉ v.1 then 1 else Nat.card (M.torsion ℓ) := by
  let G : Subgroup Gal(Ω/K) := decompGroup Gal(Ω/K) (D.place v)
  have h_zero {z : G → M.torsion ℓ} (hz : z ∈ D.allowedTorsion ℓ v) (g : G)
      (hg : ↑ℓ ∈ v.1 → κ g = 1) : z g = 0 := by
    rw [allowedTorsion, h_allowed] at hz
    exact Subtype.ext (hz g hg)
  split_ifs with hv
  · obtain ⟨δ, hδ⟩ := exists_generator_mod_ker hκ hκ_four G inferInstance
    refine Nat.card_le_card_of_injective _
      ((injective_iff_map_eq_zero ((LinearMap.proj δ).domRestrict _)).2 fun ⟨z, hz, hZ⟩ hzδ ↦ ?_)
    -- The zeros of `z` form an open subgroup that contains `δ` and the kernel of `κ`.
    exact Subtype.ext <| funext <| hδ (cocycleKer ((M.torsion ℓ).restrictTo G).ρ hZ.2)
      (fun g hg ↦ h_zero hz g fun _ ↦ hg) (hZ.1.isOpen_preimage {0} (by simp)) hzδ
  · exact (Nat.card_eq_one_iff_exists.2 ⟨0, fun ⟨z, hz, _⟩ ↦
      Subtype.ext (funext fun g ↦ h_zero hz g fun h ↦ absurd h hv)⟩).le

open _root_.Classical in
/-- Let `κ` be continuous with values in `1 + 4 ℤ_ℓ` and kernel in `U ∪ U c⁻¹`, let `ℓ ∣ m`, let
`M[ℓ]` have order `ℓ`, let the local conditions be zero away from `ℓ` and vanishing on `ker κ`
above `ℓ`, and let `K` have at least four infinite places. Then the cocycles unramified outside `S`
and the split primes have few points killed by `ℓ`, if the primes of `S` divide the level `q` and
the Frobenius elements of the split primes detect the roots of `q`-units: the number of these
points times `ℓ ^ (k + 1)` is at most `ℓ ^ #ι`, where `k` counts the primes of `S` that are not
above `ℓ`. Indeed the bound `ℓ ^ (#ι + 3)` of `exists_hasFewCocycles_torsion` loses one factor `ℓ`
for each of four infinite places and for each of these `k` primes. -/
lemma card_torsionBy_cocycles_mul_pow_le (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) [Finite M] (hm : ℓ ∣ m)
    (h_places : 4 ≤ card (InfinitePlace K)) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
      (h_card : Nat.card (M.torsion ℓ) = ℓ)
    (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥)
    {q : ℕ} [NeZero q] (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.1) {ι : Type} [Fintype ι]
      {I : Set Gal(Ω/K)}
    (s : SplitPlaces (K := K) m q I D.subgroup ι) (h_detect : s.FrobeniiDetectRoots) :
    Nat.card (Submodule.torsionBy ℕ (D.cocycles (Set.range s.v)) ℓ) *
      ℓ ^ (#{v ∈ D.localPrimes | ↑ℓ ∉ v.1} + 1) ≤ ℓ ^ card ι := by
  obtain ⟨O, I', s', h_range, h_few⟩ :=
    D.exists_hasFewCocycles_torsion hκ hκ_four hm hU h_card s h_detect
  have triv {g : Gal(Ω/K)} (hg : M.ρ g = 1) : (M.torsion ℓ).ρ g = 1 :=
    LinearMap.ext fun a ↦ Subtype.ext (LinearMap.congr_fun hg (a : M))
  -- The numbers of Selmer cocycles of `M[ℓ]` and of its allowed local cocycles at `v`.
  let sel : ℕ := Nat.card (selmerZ1 _ D.localPrimes D.place (D.allowedTorsion ℓ) (Set.range s'.v))
  let loc (v : FinPlace K) : ℕ := Nat.card ↥(D.allowedTorsion ℓ v ⊓
    Z1 ((M.torsion ℓ).restrictTo (decompGroup Gal(Ω/K) (D.place v))).ρ)
  have h_selmer : sel * ℓ ^ (#D.localPrimes + card (InfinitePlace K)) ≤
      ℓ ^ (card ι + 3) * ∏ v ∈ D.localPrimes, loc v := by
    simpa only [h_card] using selmerZ1.card_mul_pow_le (fun g hg ↦ triv (D.unramified g hg))
      D.isPlaceOver (D.allowedTorsion ℓ)
      (fun v hv ↦ Set.range_subset_iff.2 fun a ↦ D.coboundary_le v hv ⟨a.1, rfl⟩)
      (fun hc ↦ triv (D.ρ_eq_one_of_isComplexConj hc)) s' h_few hS
  set t : ℕ := Nat.card (Submodule.torsionBy ℕ (D.cocycles (Set.range s.v)) ℓ)
  set k : ℕ := #{v ∈ D.localPrimes | ↑ℓ ∉ v.1}
  set k' : ℕ := #{v ∈ D.localPrimes | ¬↑ℓ ∉ v.1}
  have h_prod : ∏ v ∈ D.localPrimes, loc v ≤ ℓ ^ k' := by
    unfold loc
    grw [D.card_allowedTorsion_le hκ hκ_four h_allowed, h_card]
    simp [prod_ite, k']
  have h_split : k + k' = #D.localPrimes := D.localPrimes.card_filter_add_card_filter_not (↑ℓ ∉ ·.1)
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (NeZero.pos ℓ) (k' + 3))
  calc t * ℓ ^ (k + 1) * ℓ ^ (k' + 3) = t * ℓ ^ (k + k' + 4) := by ring
    _ ≤ sel * ℓ ^ (#D.localPrimes + card (InfinitePlace K)) :=
      Nat.mul_le_mul (D.card_torsionBy_cocycles_le h_range (Set.finite_range _))
        (Nat.pow_le_pow_right (NeZero.pos ℓ) (by omega))
    _ ≤ ℓ ^ (card ι + 3) * ℓ ^ k' := by grw [h_selmer, h_prod]
    _ = ℓ ^ card ι * ℓ ^ (k' + 3) := by ring

end Procyclic

/-- Relations modulo `ℓ`. Let `ℓ ∣ m`, and let `M[ℓ]` have order `ℓ`. Let `κ` be a continuous
character with values in `1 + 4 ℤ_ℓ` (so its image is procyclic) whose kernel lies in `U ∪ U c⁻¹`.
Let the local condition be zero at the primes not above `ℓ` and vanishing on `ker κ` above `ℓ`. If
`K` has at least four infinite places, then for some `T ⊇ S` the reductions modulo `ℓ` of the
relations off `T` form a group of order at least `ℓ ^ (k + 1)`, where `k` counts the primes of `S`
not above `ℓ`. A relation off `T` is a continuous equivariant map from `U` to `M* = Hom(M, ℚ/ℤ)`,
unramified outside `T`, whose Frobenius values give linear relations among cocycle values at tame
generators. This is weaker than the count given by the formula of Greenberg and Wiles, which grows
with the number of infinite places; here only four of these places are used. -/
theorem exists_pow_le_card_reductions [Finite M] (hm : ℓ ∣ m)
    (h_places : 4 ≤ card (InfinitePlace K)) {κ : Gal(Ω/K) →* ℤ_[ℓ]ˣ} (hκ : Continuous κ)
    (hκ_four : ∀ g : Gal(Ω/K), 4 ∣ (κ g).1 - 1) {c : Gal(Ω/K)}
    (hU : ∀ g : Gal(Ω/K), κ g = 1 → g ∈ D.subgroup ∨ g * c ∈ D.subgroup)
    (h_card : Nat.card {a : M // ℓ • a = 0} = ℓ)
    (h_allowed : ∀ v : FinPlace K,
      D.allowed v = .pi {g : decompGroup Gal(Ω/K) (D.place v) | ↑ℓ ∈ v.1 → κ g = 1} ⊥) :
    open _root_.Classical in
    ∃ T : Finset (FinPlace K), D.localPrimes ⊆ T ∧
      ℓ ^ (#{v ∈ D.localPrimes | ↑ℓ ∉ v.1} + 1) ≤ Nat.card (D.reductions ℓ T) := by
  classical
  -- A family of split primes whose Frobenius elements detect roots, such that every family of
  -- characters that kills the values of the cocycles at the `γ i` comes from a relation off `T`.
  obtain ⟨q, _, ι, _, I, s, γ, T, hS, hST, -, h_detect, -, h_forms⟩ :=
    D.exists_splitPlaces_forall_exists_mem_relations D.avoids_one
  set t : ℕ := Nat.card (Submodule.torsionBy ℕ (D.cocycles (Set.range s.v)) ℓ)
  have h_few : t * ℓ ^ (#{v ∈ D.localPrimes | ↑ℓ ∉ v.1} + 1) ≤ ℓ ^ card ι :=
    D.card_torsionBy_cocycles_mul_pow_le hκ hκ_four hm h_places hU h_card h_allowed hS s h_detect
  have h_many : ℓ ^ card ι ≤ Nat.card (D.reductions ℓ T) * t := by
    simpa only [h_card] using D.pow_le_card_reductions_mul ℓ (Set.finite_range s.v) h_forms
  have t_pos : 0 < t := Nat.pos_of_mul_pos_left ((pow_pos (NeZero.pos ℓ) _).trans_le h_many)
  exact ⟨T, hST, Nat.le_of_mul_le_mul_left (h_few.trans (h_many.trans_eq (mul_comm _ _))) t_pos⟩

end RelationSetting

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.EvenClasses
attribute [-instance] _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Even classes and auxiliary places for Selmer cocycles

The file concerns cocycles of `Gal(Ω/E)` in the twists `O/ℓ^ν(-e)`. Here `Ω` is the algebraic
closure of `ℚ`, `E ⊆ Ω` is a CM field containing the `5040`-th roots of unity
(`New.CMFieldWithRoot5040`), and `O` is the ring of integers of a finite Galois extension of `ℚ_ℓ`
(`New.CoeffRing`). Further, `cyc` is the `ℓ`-adic cyclotomic character (`New.cyclotomicChar`),
`cyc mod N` is the one modulo `N` (`New.cyclotomicCharMod`), and `g^c = conjGal g` is the conjugate
of `g` by the chosen complex conjugation. The reciprocity law for even classes is in
`New.Congruences.FirstOrder.KummerMaps`.

## Main definitions and results

* `New.Selmer.evenClasses`: the even classes, that is the cocycles unramified off `ℓ` and a set of
  places and its conjugate that are invariant under `g ↦ g^c` and zero on the kernel of
  `cyclotomicChar` in the decomposition groups above `ℓ`.
* `New.Selmer.IsTameGeneratorFamily`: places `w j` off `ℓ`, tame generators `τ j`, and `φ j` fixing
  `μ_{ℓ^ν}`; `New.Selmer.withConjInv f` doubles a family by the `(f j ^ c)⁻¹`, which serve the
  conjugate places.
* `New.Selmer.IsPrimeTriangle`: an even class that kills the earlier elements `τ i`, and `φ i` of
  the same exponent, is killed at `τ j` up to a bounded power of `ℓ`.
* `New.Selmer.IsAuxTwist`: an auxiliary set of places with an anticyclotomic character whose values
  at tame generators are not too close to `1`.
* `New.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`: killing the doubled tame
  generators removes the ramification at the places `w j` and their conjugates.
* `New.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses`: to show that an element `b` of
  `O / ℓ ^ ν` vanishes, given an even class `c`, it is enough to test `b` with the additive maps `u`
  to `ℤ/ℓ ^ ν` for which `u ∘ c` is a cocycle of the twist `-e`; in fact every `u` has this
  property.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles of `ρ` with values in `B` that
  are unramified outside `S` and satisfy the relations `L`.
* `New.Selmer.tateTwist ℓ E O e`: the character `cyclotomicInv ℓ E O ^ e` as `1 × 1` matrices, where
  `cyclotomicInv` is `cyc⁻¹` with values in `O`.
* `New.Selmer.shaLocalSet ℓ E 1`: the elements of decomposition groups above `ℓ` with `cyc = 1`.
* `New.Z1` and `New.charRep`: the continuous cocycles of a representation, and the representation
  given by scalars through a character.
-/

namespace New.Selmer

open _root_.PadicInt

variable {ℓ : ℕ} [ThePrime ℓ] {E J : Type} [Field E] [CMFieldWithRoot5040 E]

/-- Let `ℓ` be a prime and `E` a CM field, embedded in the algebraic closure `Ω` of `ℚ`, that
contains the `5040`-th roots of unity. The value of the `ℓ`-adic cyclotomic character at any element
`a` of `Gal(Ω/E)` is congruent to `1` modulo `4` in `ℤ_[ℓ]`. -/
lemma four_dvd_cyclotomicChar_sub_one {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E]
    [CMFieldWithRoot5040 E] (a : Gal(Ω/E)) :
    (2 ^ 2 : ℤ_[ℓ]) ∣ (cyclotomicChar Ω ℓ a).val - 1 := by
  obtain rfl | h_odd := (Fact.out : ℓ.Prime).eq_two_or_odd'
  · -- `E` contains a primitive `5040`-th root of unity, which `a` fixes, and `4 ∣ 5040`.
    obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
    have h_fix : (cyclotomicCharMod Ω 5040 a).1 = (1 : ℕ) :=
      cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap E Ω).injective)
        (by simp)
    exact (pow_dvd_cyclotomicChar_sub_iff 2).2 (cyclotomicCharMod_eq_of_dvd (by norm_num) h_fix)
  · -- For odd `ℓ`, `2` is a unit of `ℤ_[ℓ]`.
    have h_unit : IsUnit ((2 : ℕ) : ℤ_[ℓ]) :=
      isUnit_iff.2 (norm_natCast_eq_one_iff.2 (Nat.coprime_two_right.2 h_odd))
    exact (h_unit.pow 2).dvd

end New.Selmer

/-! ## Detecting even classes modulo ℓ^ν -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.KummerMaps
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer maps

Throughout, `ℓ` is a prime and `E` is a CM field in the algebraic closure `Ω` of `ℚ` that contains a
primitive `5040`-th root of unity (`New.CMFieldWithRoot5040`). We pass from `E` to its maximal real
subfield `F`. We write `G = Gal(Ω/E)` and `G_F = Gal(Ω/F)`, `c` for the chosen complex conjugation
and `G_ν` for the elements of `G` that fix the `ℓ ^ ν`-th roots of unity. A Kummer map is the
restriction to `G` of a relation over `F` for the module `ℤ/ℓ^ν` on which `G_F` acts by a power of
`cyc⁺`, the extension to `G_F` of the cyclotomic character of `G` that is `1` at `c`.

* `New.Selmer.IsNuSplitPlace`: a prime of degree one off `ℓ` with a Frobenius element in `G_ν`.
* `New.Selmer.IsKummerMap`, `New.Selmer.IsKummerMap.hasKummerType`: Kummer maps are odd
  homomorphisms on `G_ν`, and conjugation by `g` multiplies those of exponent `e` by
  `cyc(g) ^ (e + 1)`.
* `New.Selmer.IsKummerMap.sum_eq_zero`: the reciprocity law for Kummer maps and even classes;
  `New.Selmer.IsKummerMap.nsmul_apply_tameGenerator_eq_zero` is the case where one term is left.
* `New.Selmer.exists_card_lt_finrank_kummerReductions`: there are many Kummer maps modulo `ℓ`.

Notions from other files:
* `New.FrobeniusDatum`: a prime `w` of `E` of prime norm, a place `valuationSubring` of `Ω` above it
  and a geometric Frobenius element `frob` at that place.
* `New.RelationSetting`: a discrete Galois module with local conditions;
  `New.RelationSetting.relations` is the module of relations off a finite set `T` of primes, in
  place of dual cocycles; `New.Selmer.IsKummerMap` spells the notion out in the case used here.
* `New.Selmer.evenClasses`: for a coefficient ring `O` and a set `S` of primes of `E`, the even
  classes in `(O/ℓ^ν)(-e)` that are unramified off `ℓ`, `S` and `S̄` and vanish on
  `shaLocalSet ℓ E 1`, the elements of `ker cyc` in decomposition groups above `ℓ`.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `N`; `New.cyclotomicChar` is the `ℓ`-adic
  one, written `cyc`.
-/

noncomputable section

namespace New.Selmer

open _root_.NumberField _root_.GRHReadable.New.Cohomology _root_.NumberField.IsCMField _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.PadicInt _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.QZ

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [CMFieldWithRoot5040 E]

/-! ### Passing to the maximal real subfield -/

/-- Let `F` be the maximal real subfield of the CM field `E`, let `Ω` be the algebraic closure of
`ℚ` and `c` the chosen complex conjugation. The map `ofGalPlus : Gal(Ω/F) → Gal(Ω/E)`, which sends
`g` and `g c` to `g` for `g ∈ Gal(Ω/E)`, is continuous. -/
lemma continuous_ofGalPlus : Continuous (ofGalPlus (E := E)) := by
  classical
  -- The two cosets are open and closed, and the map is continuous on each.
  have h_open : IsOpen ((toGalPlus E).range : Set Gal(Ω/maximalRealSubfield E)) :=
    isOpenEmbedding_toGalPlus.isOpen_range
  have h_front : frontier {σ : Gal(Ω/maximalRealSubfield E) | σ ∈ (toGalPlus E).range} = ∅ :=
    IsClopen.frontier_eq ⟨(toGalPlus E).range.isClosed_of_isOpen h_open, h_open⟩
  have h_cont : Continuous fun σ : Gal(Ω/maximalRealSubfield E) ↦
      if σ ∈ (toGalPlus E).range then σ else σ * conjPlus E :=
    continuous_id.if (fun σ hσ ↦ (h_front.subset hσ).elim) (by fun_prop)
  exact isOpenEmbedding_toGalPlus.isInducing.continuous_iff.2
    (h_cont.congr fun σ ↦ (toGalPlus_ofGalPlus σ).symm)

lemma continuous_cyclotomicPlus : Continuous (cyclotomicPlus ℓ E) :=
  ((continuous_cyclotomicChar ℓ).comp continuous_ofGalPlus).congr fun g ↦
    (cyclotomicPlus_apply g).symm

/-- Elements of `ℤ/ℓ^ν` with the same image in `ℤ/ℓ` differ by a multiple of `ℓ`. -/
lemma natCast_dvd_sub_of_cast_eq {ν : ℕ} {a b : ZMod (ℓ ^ ν)}
    (h : (a.cast : ZMod ℓ) = b.cast) : (ℓ : ZMod (ℓ ^ ν)) ∣ a - b := by
  rw [← ZMod.natCast_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff] at h
  simpa using map_dvd (Int.castRingHom (ZMod (ℓ ^ ν))) h.symm.dvd

/-- Let `x` be a finite family of `ν`-split places, and let `y` be a relation off the finite set `T`
of primes of the maximal real subfield `F`: an equivariant homomorphism from `G_ν` to the characters
`ℤ/ℓ^ν → ℚ/ℤ`, extended by zero to `G_F = Gal(Ω/F)`, unramified outside `T` and subject to a
reciprocity law. There is a function `ψ : G → ℤ/ℓ^ν` such that the value of `y` at each `g ∈ G` is
the character `a ↦ a ψ(g) / ℓ ^ ν`. -/
lemma exists_apply_toGalPlus_eq_ofZMod {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (y : (kummerSetting e hx).relations T) :
    ∃ ψ : Gal(Ω/E) → ZMod (ℓ ^ ν), ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)),
      y.val (toGalPlus E g) a = ofZMod (ℓ ^ ν) (a * ψ g) := by
  have h_tors (g : Gal(Ω/E)) : ℓ ^ ν • y.val (toGalPlus E g) 1 = 0 := by
    simp [← map_nsmul, CharP.cast_eq_zero]
  choose ψ hψ using fun g ↦ exists_ofZMod (h_tors g)
  refine ⟨ψ, fun g a ↦ ?_⟩
  -- Both sides are additive in `a` and agree at `1`.
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [← nsmul_eq_mul, map_nsmul, hψ, ← nsmul_one, map_nsmul]
  rfl

/-- Let `ℓ` be a prime, `E` a CM field that contains a primitive `5040`-th root of unity, `G_ν` the
subgroup of `Gal(Ω/E)` that fixes the `ℓ ^ ν`-th roots of unity, `x` a finite family of `ν`-split
places and `T` a finite set of primes of the maximal real subfield `F`. The Kummer maps
`ψ : Gal(Ω/E) → ℤ/ℓ^ν` of exponent `e` off `T` come from the equivariant homomorphisms from `G_ν` to
the Cartier dual of a twist of `ℤ/ℓ^ν` over `F` that are unramified outside `T` and satisfy a
reciprocity law. Then `kummerReductions e hx T`, the span over `𝔽_ℓ` of the functions
`ψ mod ℓ : G_ν → 𝔽_ℓ`, is finite. -/
lemma finite_kummerReductions {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) : Finite (kummerReductions e hx T) := by
  -- A relation determines its Kummer map, and there are finitely many relations.
  choose ψ hψ using exists_apply_toGalPlus_eq_ofZMod e hx T
  have h_fin : {ψ' | IsKummerMap e hx T ψ'}.Finite := by
    refine (Set.finite_range ψ).subset ?_
    rintro ψ' ⟨y, hy, hyψ⟩
    refine ⟨⟨y, hy⟩, funext fun g ↦ ofZMod_injective ?_⟩
    rw [← one_mul (ψ _ g), ← one_mul (ψ' g)]
    exact (hψ ⟨y, hy⟩ g 1).symm.trans (hyψ g 1)
  have : Module.Finite (ZMod ℓ) (kummerReductions e hx T) := .span_of_finite _ (h_fin.image _)
  exact Module.finite_of_finite (ZMod ℓ)

/-- Let `G_ν` be the subgroup of `G = Gal(Ω/E)` that fixes the `ℓ ^ ν`-th roots of unity, `x` a
finite family of `ν`-split places and `T` a finite set of primes of the maximal real subfield `F`.
Let `M*` be the group of characters `ℤ/ℓ^ν → ℚ/ℤ`. A relation off `T` is an equivariant homomorphism
`y : G_ν → M*`, extended by zero to `Gal(Ω/F)`, unramified outside `T` and subject to a reciprocity
law; its Kummer map `ψ : G → ℤ/ℓ^ν` is given by `y g a = a ψ(g) / ℓ ^ ν`. There are no more
reductions `Gal(Ω/F) → M* / ℓ M*` of relations than elements in the `𝔽_ℓ`-span of the reductions
`G_ν → 𝔽_ℓ` of Kummer maps, because the reduction of `y` is determined by that of `ψ`. -/
lemma card_reductions_le {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) :
    Nat.card ((kummerSetting e hx).reductions ℓ T) ≤ Nat.card (kummerReductions e hx T) := by
  have : Finite (kummerReductions e hx T) := finite_kummerReductions e hx T
  choose ψ hψ using exists_apply_toGalPlus_eq_ofZMod e hx T
  -- Choose a relation for each reduction; taking the reduction of its Kummer map is injective.
  have h_lift (f : (kummerSetting e hx).reductions ℓ T) :
      ∃ y : (kummerSetting e hx).relations T, ∀ σ, Submodule.Quotient.mk (y.1 σ) = f.1 σ := by
    obtain ⟨y, hy, h_red⟩ := Submodule.mem_map.1 f.2
    exact ⟨⟨y, hy⟩, congr_fun h_red⟩
  choose y h_red using h_lift
  have h_kummer (f : (kummerSetting e hx).reductions ℓ T) : IsKummerMap e hx T (ψ (y f)) :=
    ⟨(y f).1, (y f).2, hψ (y f)⟩
  let reduction (f : (kummerSetting e hx).reductions ℓ T) : kummerReductions e hx T :=
    ⟨reductionModL (ψ (y f)), Submodule.subset_span (Set.mem_image_of_mem _ (h_kummer f))⟩
  refine Nat.card_le_card_of_injective reduction fun f f' h ↦ Subtype.ext (funext fun σ ↦ ?_)
  rw [← h_red f σ, ← h_red f' σ, Submodule.Quotient.eq]
  by_cases hσ : σ ∈ (kummerSetting e hx).subgroup
  · -- On `G_ν` the two Kummer maps differ by `ℓ t`.
    obtain ⟨g, rfl⟩ := hσ.1
    have h_cast : ((ψ (y f) g).cast : ZMod ℓ) = (ψ (y f') g).cast :=
      congr_fun (congr_arg Subtype.val h) ⟨g, toGalPlus_mem_cyclotomicKerPlus_iff.1 hσ⟩
    obtain ⟨t, ht⟩ := natCast_dvd_sub_of_cast_eq h_cast
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨(ofZMod (ℓ ^ ν)).comp (.mulRight t), Submodule.mem_top, CharacterModule.ext _ fun a ↦ ?_⟩
    change ofZMod (ℓ ^ ν) (ℓ * a * t) = (y f).1 (toGalPlus E g) a - (y f').1 (toGalPlus E g) a
    rw [hψ (y f), hψ (y f'), mul_comm _ a, mul_assoc, ← ht, mul_sub, map_sub]
    rfl
  · simp [(y f).2.eq_zero_of_notMem σ hσ, (y f').2.eq_zero_of_notMem σ hσ]

/-- Let `ℓ` be a prime, `ν > 0`, `E` a CM field in the algebraic closure `Ω` of `ℚ` that contains a
primitive `5040`-th root of unity, `F` its maximal real subfield and `G_ν` the subgroup of
`G = Gal(Ω/E)` that fixes the `ℓ ^ ν`-th roots of unity. Let the `x i` be finitely many `ν`-split
places above distinct primes of `F`, and let `E` have at least four infinite places. A Kummer map
`ψ : G → ℤ/ℓ^ν` of exponent `e` off `T` comes from an equivariant homomorphism from `G_ν` to the
Cartier dual of a twist of `ℤ/ℓ^ν` over `F`, unramified outside `T` and subject to a reciprocity
law; conjugation by `g ∈ G` multiplies it by `cyc(g) ^ (e + 1)`. Then there is a finite set `T` of
primes of `F`, containing those above `ℓ` or below the `x i`, such that the functions
`ψ mod ℓ : G_ν → 𝔽_ℓ` span a space of dimension greater than the number of the `x i`. -/
theorem exists_card_lt_finrank_kummerReductions {ν : ℕ} (hν : 0 < ν) (e : ℕ)
    (h_places : 4 ≤ card (InfinitePlace E)) {I : Type} [Fintype I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (x_inj : Injective fun i : I ↦ primeBelowPlus (x i).place) :
    ∃ T : Finset (FinPlace (maximalRealSubfield E)), familyPrimes ℓ x ⊆ T ∧
      card I < Module.finrank (ZMod ℓ) (kummerReductions e hx T) := by
  classical
  let D := kummerSetting e hx
  have hℓ_dvd : ℓ ∣ ℓ ^ ν := dvd_pow_self ℓ hν.ne'
  -- The kernel of `cyc⁺` lies in `G_ν ∪ G_ν c`.
  have h_ker (g : Gal(Ω/maximalRealSubfield E)) (hg : cyclotomicPlus ℓ E g = 1) :
      g ∈ D.subgroup ∨ g * conjPlus E ∈ D.subgroup := by
    have h_mem : toGalPlus E (ofGalPlus g) ∈ D.subgroup :=
      toGalPlus_mem_cyclotomicKerPlus_iff.2
        ((cyclotomicPlusMod_apply ν g).symm.trans (cyclotomicPlusMod_eq_one ν hg))
    rw [toGalPlus_ofGalPlus] at h_mem
    split at h_mem <;> simp [h_mem]
  have h_torsion : Nat.card {a : tateTwistPlus ℓ E ν e // ℓ • a = 0} = ℓ :=
    (IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (ℓ ^ ν)) ℓ).trans
      (by simp [Nat.gcd_eq_right hℓ_dvd])
  obtain ⟨T, hT, h_count⟩ : ∃ T : Finset (FinPlace (maximalRealSubfield E)),
      familyPrimes ℓ x ⊆ T ∧
        ℓ ^ (#{u ∈ D.localPrimes | ↑ℓ ∉ u.1} + 1) ≤ Nat.card (D.reductions ℓ T) :=
    -- The last argument is the definition of the local conditions above `ℓ` in `kummerSetting`.
    D.exists_pow_le_card_reductions hℓ_dvd (by rwa [card_infinitePlace_eq_card_infinitePlace E])
      continuous_cyclotomicPlus (fun g ↦ four_dvd_cyclotomicChar_sub_one _) h_ker h_torsion fun _ ↦
        rfl
  refine ⟨T, hT, ?_⟩
  have h_primes : card I ≤ #{u ∈ D.localPrimes | ↑ℓ ∉ u.1} :=
    card_le_card_of_injOn (fun i ↦ primeBelowPlus (x i).place)
      (by simp [D, kummerSetting, mem_familyPrimes, (hx _).1]) x_inj.injOn
  have h_pow : ℓ ^ (card I + 1) ≤ ℓ ^ Module.finrank (ZMod ℓ) (kummerReductions e hx T) := calc
    _ ≤ ℓ ^ (#{u ∈ D.localPrimes | ↑ℓ ∉ u.1} + 1) := Nat.pow_le_pow_right NeZero.one_le (by gcongr)
    _ ≤ Nat.card (D.reductions ℓ T) := h_count
    _ ≤ Nat.card (kummerReductions e hx T) := card_reductions_le e hx T
    _ = _ := have := finite_kummerReductions e hx T
      by simp [Module.natCard_eq_pow_finrank (K := ZMod ℓ)]
  exact (Nat.pow_le_pow_iff_right (Fact.out : ℓ.Prime).one_lt).1 h_pow

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TrianglePrimes
attribute [-instance] _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.OddPart end GRHReadable.New.OddPart
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Taylor–Wiles places in a triangle for the even classes, with prescribed Frobenii

Auxiliary (Taylor–Wiles) places that cut down the even classes of the Tate twists, with Frobenius
data in a prescribed set.

The places are indexed by an exponent e > 0 and a test point, and are chosen one after another. Step
1 finds a new Kummer map (`New.Selmer.IsKummerMap`) and an element that the earlier maps kill and at
which the value of the new map is a given product. Step 2 gets from Chebotarev's theorem a place
whose Frobenius element has twice these values under the maps, and at which even classes take twice
their value at the test point. Step 3 applies the reciprocity law of each Kummer map at its own
place and the later ones.

Throughout, ℓ is a prime, Ω is the algebraic closure of ℚ, and E is a CM field embedded in Ω that
contains a primitive 5040-th root of unity (`New.CMFieldWithRoot5040`); F is its maximal real
subfield, and `New.Selmer.primeBelowPlus` w is the prime of F below a prime w of E.
`New.cyclotomicChar` (written cyc) is the ℓ-adic cyclotomic character; G_ν is the kernel of its
reduction `New.cyclotomicCharMod` modulo ℓ^ν, and `New.conjGal` is the conjugation of Galois
elements by complex conjugation. The letter γ denotes a Galois element that separates the exponents;
in `New.Selmer.exists_isPrimeTriangle` it generates the Galois group modulo the kernel of cyc, and
the triangle is stated for γ⁻¹.

* `New.Selmer.exists_isPrimeTriangle`: for each ν > 0 there are Taylor–Wiles places of level ℓ^ν,
  indexed by one finite ordered set, that satisfy `New.Selmer.IsPrimeTriangle` and have their
  Frobenius data in a prescribed set.

Notions from other files:
* `New.CoeffRing`: The coefficient rings: rings of integers of the finite Galois extensions of ℚ_ℓ
  inside its algebraic closure.
* `New.Selmer.evenClasses`: The even classes: cocycles c in (O/ℓ^ν)(−e), O a coefficient ring,
  unramified off ℓ and a given set of places with their conjugates, with c(`conjGal` g) = c(g), that
  vanish on the elements of trivial cyc in the decomposition groups above ℓ.
* `New.Selmer.IsNuSplitPlace`: A condition on Frobenius data (w, A, σ), which consist of w of prime
  norm, A a place of Ω above w and σ a geometric Frobenius at A: w is not above ℓ, σ fixes μ_{ℓ^ν}.
* `New.Selmer.HasKummerType`: A continuous map to ℤ/ℓ^ν, an odd homomorphism on G_ν, that
  conjugation by a multiplies by cyc(a)^(e + 1); Kummer maps of exponent e have it.
* `New.Selmer.IsKummerMap`: A Kummer map of exponent e for a finite family x of split places, off a
  finite set T of primes of F: the restriction to Gal(Ω/E) of a relation over F. It has the Kummer
  type of exponent e and is unramified off T. For a finite family w of split places above distinct
  primes of F outside T it satisfies a reciprocity law: a linear relation among the values of a
  cocycle over F at the tame generators of w, with the values of the map at the Frobenius elements
  of w as coefficients. The cocycle must satisfy local conditions at the primes above ℓ and below
  the places of x.
* `New.Selmer.IsPrimeTriangle`: Ordered places whose tame generators and Frobenius elements cut down
  the even classes one after another, up to given powers of ℓ.
* `New.mostFrobenii`: The filter of most Frobenii. A set X of data (w, A, σ) belongs to it if each
  nonempty open set of Galois elements has a nonempty open part U such that, for almost all w, X
  contains every datum with σ ∈ U.
* `New.mostFrobeniiAt`: The filter of most Frobenii near g: the same filter, refined by the
  condition that σ lies near g.

## Relation to the literature

Taylor–Wiles primes, equally many at every ℓ-power level, are chosen in triangular form by means of
a count over the real subfield, which gives reciprocity laws for even classes in Tate twists. Each
new Frobenius kills the earlier Kummer maps but not the new one, and their reciprocity laws remove
the even classes. No bound for the even classes is needed; for small ℓ congruences between the
twists cost a power of ℓ for each prime. Tame ramification governed by Frobenius in the Kummer field
of units and the inductive choice of primes at every level are known. Related work: Gras–Munnier,
Extensions cycliques T-totalement ramifiées, 1998; Hajir–Maire–Ramakrishna, Tame Z/pZ-extensions
with prescribed ramification, 2022; Taylor–Wiles, Ring-theoretic properties of certain Hecke
algebras, 1995; Darmon–Diamond–Taylor, Fermat's Last Theorem (2.19), 1995; Dotto–Thorne, Residually
reducible representations of rank 2, 2026.
-/

open _root_.GRHReadable.New _root_.GRHReadable.New.Patching _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Filter _root_.PadicInt _root_.WellFoundedLT _root_.GRHReadable.New.OddPart

/-- Let `ℓ` be a prime, `Ω` the algebraic closure of `ℚ`, and `E ⊆ Ω` a CM field with a primitive
`5040`-th root of unity and at least four infinite places. Let `ν > 0`, and let `G_ν ≤ Gal(Ω/E)` be
the subgroup that fixes the `ℓ ^ ν`-th roots of unity. Let `x` be a finite family of split places
above distinct primes of the real subfield `F`, and let `v i : G_ν → ℤ/ℓ` be any maps with the same
indices. Then for some finite set `T` of primes of `F` that contains `familyPrimes ℓ x` (the primes
above `ℓ` or below the `x i`), some Kummer map `ψ` of exponent `e` for `x` off `T` has its reduction
`G_ν → ℤ/ℓ` outside the span of the `v i`. -/
lemma New.Selmer.exists_isKummerMap_notMem_span_oai {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} (hν : 0 < ν) (e : ℕ) (h_inf_places : 4 ≤ Core.numInfPlaces E)
    {I : Type} [Fintype I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (primeBelow_inj : Injective fun i : I ↦ primeBelowPlus (x i).place)
    (v : I → (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker → ZMod ℓ) :
    ∃ (T : Finset (FinPlace (NumberField.maximalRealSubfield E))) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)),
      familyPrimes ℓ x ⊆ T ∧ IsKummerMap e hx T ψ ∧
        reductionModL ψ ∉ Submodule.span (ZMod ℓ) (Set.range v) := by
  obtain ⟨T, hT, h_dim⟩ : ∃ T, familyPrimes ℓ x ⊆ T ∧
      Fintype.card I < Module.finrank (ZMod ℓ) (kummerReductions e hx T) :=
    exists_card_lt_finrank_kummerReductions hν e h_inf_places hx primeBelow_inj
  by_contra! h_mem
  -- Otherwise the Kummer reductions would span at most as many dimensions as there are maps `v`.
  have h_le : kummerReductions e hx T ≤ Submodule.span (ZMod ℓ) (Set.range v) :=
    Submodule.span_le.2 <| Set.image_subset_iff.2 fun ψ hψ ↦ h_mem T ψ hT hψ
  have : Module.Finite (ZMod ℓ) (Submodule.span (ZMod ℓ) (Set.range v)) :=
    .span_of_finite _ (Set.finite_range v)
  exact h_dim.not_ge ((Submodule.finrank_mono h_le).trans (finrank_range_le_card v))
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.exists_isKummerMap_notMem_span_oai := @GRHReadable.New.Selmer.exists_isKummerMap_notMem_span_oai
