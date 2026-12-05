-- Prove2me | solution 1 for WeilConjectures.Etale.integralClosure_finite_and_exists_isEtaleAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:10.015322+00:00
-- url     : https://prove2.me/submissions/fcc47eef-c382-456a-951e-509bfdaae395

import Mathlib
import Theorems.hex_88.hex_96.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_of_disjoint
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.integralClosure_finite_and_exists_isEtaleAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open scoped nonZeroDivisors

namespace WeilConjectures.Etale

/-- The integral closure in a finite étale generic algebra is finite and generically étale -/
theorem _root_.solution (A B BF E : Type) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra A B]
    [FaithfulSMul A B] [CommRing BF] [IsDomain BF] [Algebra B BF]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) BF]
    [CommRing E] [IsDomain E] [Algebra B E] [Algebra BF E] [IsScalarTower B BF E]
    [Module.Finite BF E] [Algebra.Etale BF E] :
    Module.Finite B (integralClosure B E) ∧ ∃ f : A, f ≠ 0 ∧
      ∀ (Q : Ideal (integralClosure B E)) [Q.IsPrime],
        algebraMap B (integralClosure B E) (algebraMap A B f) ∉ Q → Algebra.IsEtaleAt B Q := by
  classical
  set S := Algebra.algebraMapSubmonoid B A⁰ with hSdef
  have hS : S ≤ B⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h ↦ (nonZeroDivisors.ne_zero ha)
      (FaithfulSMul.algebraMap_injective A B (h.trans (map_zero _).symm))
  haveI : IsIntegrallyClosed BF := isIntegrallyClosed_of_isLocalization (R := B) (S := BF) S hS
  haveI : IsNoetherianRing BF := IsLocalization.isNoetherianRing S BF inferInstance
  haveI : FaithfulSMul BF E := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  haveI : IsIntegrallyClosed E := by
    refine IsIntegrallyClosed.of_localization_maximal fun m _ hm ↦ ?_
    haveI := hm.isPrime
    exact (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime BF E m
      (Localization.AtPrime m)).2
  set C₁ := integralClosure B E

  let K := FractionRing B
  let L := FractionRing E
  have hSu : ∀ s : S, IsUnit (algebraMap B K s) := fun ⟨s, hs⟩ ↦
    IsLocalization.map_units K (⟨s, hS hs⟩ : B⁰)
  letI : Algebra BF K := (IsLocalization.lift (M := S) (S := BF) hSu).toAlgebra
  haveI : IsScalarTower B BF K := IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hSu).symm
  haveI : IsFractionRing BF K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S BF K
  haveI : FaithfulSMul B E := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq B BF E]
    exact (FaithfulSMul.algebraMap_injective BF E).comp (IsLocalization.injective BF hS)
  haveI : FaithfulSMul B L := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq B E L]
    exact (IsFractionRing.injective E L).comp (FaithfulSMul.algebraMap_injective B E)
  letI : Algebra K L := FractionRing.liftAlgebra B L
  haveI : IsScalarTower B BF L := IsScalarTower.of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply B E L, IsScalarTower.algebraMap_apply B BF E,
      ← IsScalarTower.algebraMap_apply BF E L]
  haveI : IsScalarTower BF K L := IsScalarTower.of_algebraMap_eq' (by
    refine IsLocalization.ringHom_ext S ?_
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq])
  haveI : Module.Finite K L := Module.Finite.of_isLocalization BF E (Rₚ := K) (Sₚ := L) BF⁰
  haveI : Algebra.IsSeparable K L := by
    haveI : Algebra.FormallyUnramified E L := Algebra.FormallyUnramified.of_isLocalization E⁰
    haveI : Algebra.FormallyUnramified BF L := Algebra.FormallyUnramified.comp BF E L
    haveI : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_restrictScalars BF K L
    exact Algebra.FormallyUnramified.isSeparable K L
  haveI : IsIntegralClosure C₁ B L := by
    refine ⟨(IsFractionRing.injective E L).comp Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
    · have hxE : IsIntegral E x := hx.tower_top
      obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := E) (K := L)).mp hxE
      have hy : IsIntegral B y := (isIntegral_algHom_iff (IsScalarTower.toAlgHom B E L)
        (IsFractionRing.injective E L)).mp hx
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact (y.2.map (IsScalarTower.toAlgHom B E L))
  have hfin : Module.Finite B C₁ := IsIntegralClosure.finite B K L C₁
  refine ⟨hfin, ?_⟩

  haveI := hfin
  haveI : Algebra.FinitePresentation B C₁ := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hopen := Algebra.isOpen_etaleLocus (R := B) (A := C₁)
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hopen.isClosed_compl
  set S' := Algebra.algebraMapSubmonoid C₁ S
  have hgen : ∀ (Q : Ideal C₁) [Q.IsPrime], Disjoint (Q : Set C₁) S' → Algebra.IsEtaleAt B Q :=
    fun Q _ hQ ↦ isEtaleAt_integralClosure_of_disjoint A B BF E Q hQ
  have hmeet : ¬ Disjoint (I : Set C₁) S' := by
    intro hdisj
    obtain ⟨Q, hQ, hIQ, hQdisj⟩ := Ideal.exists_le_prime_disjoint I S' hdisj
    have hmem : (⟨Q, hQ⟩ : PrimeSpectrum C₁) ∈ (Algebra.etaleLocus B C₁)ᶜ := by
      rw [hI]
      exact hIQ
    exact hmem (Algebra.mem_etaleLocus_iff.mpr (hgen Q hQdisj))
  obtain ⟨s, hsI, hsS⟩ := Set.not_disjoint_iff.mp hmeet
  obtain ⟨b, ⟨f, hf, rfl⟩, rfl⟩ := hsS
  refine ⟨f, nonZeroDivisors.ne_zero hf, fun Q _ hfQ ↦ ?_⟩
  have hnot : (⟨Q, inferInstance⟩ : PrimeSpectrum C₁) ∉ (Algebra.etaleLocus B C₁)ᶜ := by
    rw [hI]
    exact fun h ↦ hfQ (h hsI)
  exact Algebra.mem_etaleLocus_iff.mp (not_not.mp hnot)

end WeilConjectures.Etale
end

end
