-- Prove2me | solution 1 for N25.GlobalKummer.division_quotient_class_zero
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:09:10.771734+00:00
-- url     : https://prove2.me/submissions/d3e1ef71-a00c-4d3a-84e5-eb75d77de0c7

import Mathlib
import Theorems.hex_f8.hex_ef.Thm_N25_GlobalKummer_quotientDivisionCocycle_levelS
import Definitions.hex_79.hex_9e.Def_N25_GlobalKummerQuotient
import Definitions.hex_3a.hex_ab.Def_N25_GlobalKummerRamification
import Definitions.hex_43.hex_1c.Def_N25_LocalKummerKernel
import Definitions.hex_b2.hex_c5.Def_N25_KummerFactorization
import Definitions.hex_ed.hex_ab.Def_N25_LocalKummerEquivariance
import Theorems.hex_8d.hex_42.Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Theorems.hex_99.hex_f5.Thm_ModularCurve_reductionQExpModL_gammaH_smul_eq_self_of_mem_inertiaSubgroupIn
import Theorems.hex_17.hex_8f.Thm_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.hex_c1.hex_33.Def_N25
import Theorems.hex_84.hex_44.Thm_ModularCurve_exists_finiteDimensional_forall_mem_fixingSubgroup_smul_eq_place_laurentBaseChange
import Theorems.hex_e1.hex_e4.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_qExpFunctionFieldC
import Theorems.hex_5a.hex_d7.Thm_groupCohomology_exists_isUnramifiedOutside_forall_apply_eq_one_of_smooth
import Theorems.hex_dd.hex_c5.Thm_N25_GlobalKummer_cyclotomic_cocycle_kummer
import Definitions.hex_ea.hex_c3.Def_N25_GlobalKummerSequence
import Definitions.hex_42.hex_b8.Def_GroupCohomology_Kummer
import Theorems.hex_f3.hex_3b.Thm_groupCohomology_Kummer_exists_kummerCocycle_eq_of_isMulCocycle1_of_level
import Theorems.hex_04.hex_94.Thm_N25_GlobalKummer_cyclotomic_coboundary_of_valuations
import Theorems.hex_be.hex_60.Thm_N25_GlobalKummer_radical_fixed_of_cocycle_zero
import Theorems.hex_9e.hex_29.Thm_N25_GlobalKummer_local_kummer_coordinates
import Definitions.hex_eb.hex_92.Def_N25_LocalFiniteFlatClasses
import Theorems.hex_92.hex_57.Thm_N25_GlobalKummer_quotient_zero_on_inertia
import Theorems.hex_0d.hex_77.Thm_N25_GlobalKummer_quotient_zero_on_five_inertia
import Definitions.hex_1d.hex_ed.Def_N25_LocalKummerOperators
import Definitions.hex_97.hex_84.Def_N25_LocalKummerCharacter
import Theorems.hex_59.hex_bd.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_cyclotomicCharacter_eq
import Theorems.hex_b1.hex_46.Thm_ValuationSubring_exists_mem_inertiaSubgroupIn_padicIntegers_localGaloisToGlobal_eq
import Theorems.hex_98.hex_11.Thm_ExtCitation_cycloChar_primeLocalToGlobal_eq_one_of_mem_inertia
import Theorems.hex_31.hex_3b.Thm_ExtCitation_exists_isFrobeniusAt_apply_primeLocalToGlobal
import Theorems.hex_6c.hex_3e.Thm_ValuationSubring_cycloChar_eq_unitOfCoprime_of_isFrobeniusAt
import Theorems.hex_a5.hex_a0.Thm_ExtCitation_liesOverPrime_primeLocalPlace
import Definitions.hex_13.hex_92.Def_N25_LocalFiveArithmetic
import Theorems.hex_f2.hex_5a.Thm_N25_GlobalKummer_divisionCocycle_isFiniteFlat_of_ordinary
import Definitions.hex_66.hex_95.Def_N25_OrdinaryKummerFiniteFlat
import Theorems.hex_f4.hex_06.Thm_groupCohomology_IsFiniteFlatCocycle_map_of_surjective
import Definitions.hex_6b.hex_d7.Def_GroupCohomology_CocycleExtensionAction
import Definitions.hex_ad.hex_2b.Def_GroupCohomology_FiniteFlatCocycle
import Theorems.hex_e6.hex_3a.Thm_HopfAlgebra_exists_finiteFlat_padicInt_withConv_equiv_subquotient
import Theorems.hex_25.hex_74.Thm_groupCohomology_IsFiniteFlatCocycle_valuation_dvd_of_multiplicative_coordinates
import Theorems.hex_44.hex_c8.Thm_HopfAlgebra_exists_units_forall_inertia_apply_eq_of_inertiaCyclotomic_submonoid_padicInt
import Theorems.hex_e9.hex_1d.Thm_PadicAlgCl_exists_mem_inertiaSubgroupIn_apply_ne_of_forall_pow_eq_of_not_dvd_valuation
import Theorems.hex_b5.hex_7b.Thm_ValuationSubring_dvd_padicValRat_of_inertia_fixed_radical
import Theorems.hex_75.hex_54.Thm_ValuationSubring_isDiscreteValuationRing_comap_fixedField_inertiaSubgroupIn
import Theorems.hex_4c.hex_5b.Thm_ValuationSubring_valuation_ratCast_eq_zpow_padicValRat
import Theorems.hex_72.hex_14.Thm_N25_n5Surj
import Definitions.hex_20.hex_d4.Def_N25_LocalFiveCondition
import Definitions.hex_63.hex_26.Def_N25_RatPointModel
import Definitions.hex_72.hex_d3.Def_N25_LocalCarrier
import Theorems.hex_63.hex_de.Thm_AlgebraicGeometry_Scheme_exists_specMap_fixedField_comp_eq_of_forall_comp_eq
import Theorems.hex_8d.hex_4b.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul
import Theorems.hex_1d.hex_1d.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
import Theorems.hex_8e.hex_a9.Thm_AlgebraicGeometry_existsUnique_section_comp_eq_of_isFinite_of_isAlgClosed
import Definitions.hex_54.hex_95.Def_N25_LocalFiveIntegralPoints
import Definitions.hex_65.hex_80.Def_GoodReductionJacobian_RelativeGroupLawBaseChange
import Theorems.hex_09.hex_5d.Thm_HenselianLocalRing_of_isAdicComplete_maximalIdeal
import Theorems.hex_a5.hex_12.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback
import Theorems.hex_5c.hex_11.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Theorems.hex_c1.hex_88.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_schemeHomOverComp_eq_and_nsmul_eq_of_henselianLocalRing
import Theorems.hex_1e.hex_60.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing

set_option autoImplicit false

noncomputable section

namespace N25.GlobalKummer

local instance quotientVanishingPrimeSeventyOne_sdb5021 : Fact (Nat.Prime 71) := ⟨by decide⟩

local instance quotientVanishingPrimeFive_sdb5021 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The multiplicative image of the actual global division class vanishes:
its Kummer parameter has valuation divisible by 71 at every rational prime. -/
theorem _root_.solution
    (hPhi : PhiFiveZero) (K2 : K2Rows) (hN71 : OrdinaryKummerFiniteFlat)
    (P : ↥M) (Q : J) (hQ : piEnd Q = (P : J)) :
    groupCohomology.H1π cyclotomicRep (quotientDivisionCocycle hPhi K2 P Q hQ) = 0 := by
  let c := quotientDivisionCocycle hPhi K2 P Q hQ
  obtain ⟨e, a, α, he, hα, hc⟩ := cyclotomic_cocycle_kummer c
    (quotientDivisionCocycle_levelS hPhi K2 P Q hQ).isLevelConstant₁
  apply (cyclotomic_coboundary_of_valuations c e he a α hα hc ?_).2
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hp71 : p = 71
  · subst p
    let r := localGaloisToGlobal 71
    let cg := divisionCocycle hPhi P Q hQ
    let d : groupCohomology.cocycles₁ (localKernelRep hPhi) :=
      ⟨fun σ => cg (r σ), by
        apply (groupCohomology.mem_cocycles₁_iff _).mpr
        intro σ τ
        change cg (r (σ * τ)) = (vRep hPhi).ρ (r σ) (cg (r τ)) + cg (r σ)
        rw [map_mul]
        exact (groupCohomology.mem_cocycles₁_iff _).mp cg.property (r σ) (r τ)⟩
    let f : groupCohomology.cocycles₁ localCyclotomicRep :=
      ⟨fun σ => c (r σ), by
        apply (groupCohomology.mem_cocycles₁_iff _).mpr
        intro σ τ
        change c (r (σ * τ)) = cyclotomicRep.ρ (r σ) (c (r τ)) + c (r σ)
        rw [map_mul]
        exact (groupCohomology.mem_cocycles₁_iff _).mp c.property (r σ) (r τ)⟩
    have hd := divisionCocycle_isFiniteFlat_of_ordinary hPhi hN71 P Q hQ
    have hf := groupCohomology.IsFiniteFlatCocycle.map_of_surjective 71
      (localKernelRep hPhi).ρ localCyclotomicRep.ρ d f
      (kernelQuotient hPhi K2).hom.toLinearMap K2.q_surjective
      (fun σ v => Rep.hom_comm_apply (kernelQuotient hPhi K2) (r σ) v)
      (fun _ => rfl) hd
    obtain ⟨μ, hμinj, hμzero, hμadd, hμroot, hμact, hγ, hKummer⟩ :=
      local_kummer_coordinates c e he a α hα hc
    have hv := groupCohomology.IsFiniteFlatCocycle.valuation_dvd_of_multiplicative_coordinates
      71 (by decide) localCyclotomicRep.ρ f hf μ hμinj hμzero hμadd hμroot hμact
      (algebraMap ℚ ℚ_[71] (a : ℚ)) (padicEmbedding 71 (α : AlgebraicClosure ℚ)) hγ hKummer
    change (71 : ℤ) ∣ Padic.valuation ((a : ℚ) : ℚ_[71]) at hv
    rw [Padic.valuation_ratCast] at hv
    exact hv
  · let A := ExtCitation.primeLocalPlace (⟨p, hp⟩ : Nat.Primes)
    have hA : A.LiesOverPrime p := ExtCitation.liesOverPrime_primeLocalPlace ⟨p, hp⟩
    apply ValuationSubring.dvd_padicValRat_of_inertia_fixed_radical A p hA 71 a α hα.symm
    intro σ hσ
    apply radical_fixed_of_cocycle_zero c e α hc σ
    by_cases hp5 : p = 5
    · subst p
      exact quotient_zero_on_five_inertia hPhi K2 n5Surj P Q hQ σ hσ
    · exact quotient_zero_on_inertia hPhi K2 P Q hQ hp5 hp71 A hA σ hσ

end N25.GlobalKummer
