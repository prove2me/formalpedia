-- Prove2me | solution 1 for NumberField.isUnramifiedAt_of_subring
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:57:15.720504+00:00
-- url     : https://prove2.me/submissions/8afaa26f-d0a0-4ffa-a77d-160bd309ccde

import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped TensorProduct

namespace NFUS

theorem G {A0 A1 L : Type*} [CommRing A0] [CommRing A1] [Field L] [IsDomain A0] [IsDomain A1]
    [Algebra A0 A1] [Algebra A1 L] [Algebra A0 L] [IsScalarTower A0 A1 L] [CharZero L]
    [IsFractionRing A0 L] [Module.Finite ℤ A1] [Module.Finite ℤ A0]
    (hinj : Function.Injective (algebraMap A1 L))
    (q1 : Ideal A1) [q1.IsPrime] (hq1 : q1 ≠ ⊥)
    [Algebra.IsUnramifiedAt ℤ (q1.comap (algebraMap A0 A1))] :
    Algebra.IsUnramifiedAt ℤ q1 := by
  set q0 : Ideal A0 := q1.comap (algebraMap A0 A1) with hq0
  have hA01 : Function.Injective (algebraMap A0 A1) := by
    intro a b h
    apply IsFractionRing.injective A0 L
    rw [IsScalarTower.algebraMap_apply A0 A1 L, IsScalarTower.algebraMap_apply A0 A1 L b, h]
  have hZA1 : Function.Injective (algebraMap ℤ A1) := by
    intro a b h
    have : algebraMap ℤ L a = algebraMap ℤ L b := by
      rw [IsScalarTower.algebraMap_apply ℤ A1 L, IsScalarTower.algebraMap_apply ℤ A1 L b, h]
    simpa using this
  have hZA0 : Function.Injective (algebraMap ℤ A0) := by
    intro a b h
    apply hZA1
    rw [IsScalarTower.algebraMap_apply ℤ A0 A1, IsScalarTower.algebraMap_apply ℤ A0 A1 b, h]
  have hp1 : q1.comap (algebraMap ℤ A1) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq1
    have : Algebra.IsIntegral ℤ A1 := Algebra.IsIntegral.of_finite ℤ A1
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  have hq0ne : q0 ≠ ⊥ := by
    intro h
    apply hp1
    have : q1.comap (algebraMap ℤ A1) = q0.comap (algebraMap ℤ A0) := by
      rw [hq0, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    rw [this, h]; exact Ideal.comap_bot_of_injective _ hZA0
  set p : Ideal ℤ := q0.under ℤ with hp
  have hpne : p ≠ ⊥ := by
    intro h
    apply hp1
    have : q1.comap (algebraMap ℤ A1) = p := by
      rw [hp, hq0, Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    rw [this, h]
  have hpprime : p.IsPrime := inferInstance
  let R0 := Localization.AtPrime q0
  have hnoeth : IsNoetherianRing A0 := Algebra.FiniteType.isNoetherianRing ℤ A0
  let := Localization.AtPrime.algebraOfLiesOver p q0
  have hmap : p.map (algebraMap ℤ R0) = IsLocalRing.maximalIdeal R0 :=
    ((Algebra.isUnramifiedAt_iff_map_eq ℤ p q0).mp inferInstance).2
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal p).principal
  have hgne : g ≠ 0 := by
    rintro rfl
    apply hpne; rw [hg]; simp
  have hprin : (IsLocalRing.maximalIdeal R0).IsPrincipal := by
    rw [← hmap, hg, Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have hnf : ¬ IsField R0 := by
    intro hf
    have h0 : IsLocalRing.maximalIdeal R0 = ⊥ := (IsLocalRing.isField_iff_maximalIdeal_eq).mp hf
    rw [← hmap, hg, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot] at h0
    have : Function.Injective (algebraMap ℤ R0) := by
      rw [IsScalarTower.algebraMap_eq ℤ A0 R0]
      exact (IsLocalization.injective R0 (Ideal.primeCompl_le_nonZeroDivisors q0)).comp hZA0
    exact hgne (this (by simpa using h0))
  have hIC : IsIntegrallyClosed R0 :=
    by
    have h := IsDiscreteValuationRing.TFAE R0 hnf
    have h2 := h.out 4 3
    exact (h2.mp hprin).1
  have hne : ∀ y : q0.primeCompl, algebraMap A0 L (y : A0) ≠ 0 := by
    intro y h
    have : (y : A0) = 0 := (IsFractionRing.injective A0 L) (by rw [h, map_zero])
    exact y.2 (by rw [this]; exact q0.zero_mem)
  let gL : R0 →+* L := IsLocalization.lift (M := q0.primeCompl) (g := algebraMap A0 L)
    (fun y => (IsUnit.mk0 _ (hne y)))
  letI : Algebra R0 L := gL.toAlgebra
  have : IsScalarTower A0 R0 L := IsScalarTower.of_algebraMap_eq' (by
    rw [RingHom.algebraMap_toAlgebra]; exact (IsLocalization.lift_comp _).symm)
  have : IsScalarTower ℤ R0 L := AddCommGroup.intIsScalarTower
  have : IsFractionRing R0 L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q0.primeCompl R0 L
  have hC : ∀ x ∈ q1, ∃ S : A0, S ∉ q0 ∧ ∃ c : A0,
      algebraMap A0 A1 S * x = algebraMap ℤ A1 g * algebraMap A0 A1 c := by
    intro x hx
    have hint : IsIntegral R0 (algebraMap A1 L x) := by
      have h0 : Algebra.IsIntegral ℤ A1 := Algebra.IsIntegral.of_finite ℤ A1
      have h1 : Algebra.IsIntegral A0 A1 := Algebra.IsIntegral.tower_top ℤ
      exact ((Algebra.IsIntegral.isIntegral (R := A0) x).map (IsScalarTower.toAlgHom A0 A1 L)).tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj q0.primeCompl y
    simp only at hat
    have h1 : algebraMap A1 L x * algebraMap A0 L (t : A0) = algebraMap A0 L a := by
      have := congrArg (algebraMap R0 L) hat
      rw [map_mul, hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
      exact this
    have h2 : x * algebraMap A0 A1 (t : A0) = algebraMap A0 A1 a := by
      apply hinj
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact h1
    have haq : a ∈ q0 := by
      show algebraMap A0 A1 a ∈ q1
      rw [← h2]; exact q1.mul_mem_right _ hx
    have h3 : algebraMap A0 R0 a ∈ IsLocalRing.maximalIdeal R0 :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q0 a).mpr haq
    rw [← hmap, hg, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at h3
    obtain ⟨r, hr⟩ := h3
    obtain ⟨⟨c', t'⟩, hct⟩ := IsLocalization.surj q0.primeCompl r
    simp only at hct
    have h4 : algebraMap A0 R0 (c' * algebraMap ℤ A0 g) = algebraMap A0 R0 ((t' : A0) * a) := by
      rw [map_mul, map_mul, ← hct, ← hr, ← IsScalarTower.algebraMap_apply]
      ring
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q0.primeCompl R0).mp h4
    refine ⟨(u : A0) * t' * t, ?_, (u : A0) * c', ?_⟩
    · exact (u * t' * t).2
    · calc algebraMap A0 A1 ((u : A0) * t' * t) * x
          = algebraMap A0 A1 ((u : A0) * t') * (x * algebraMap A0 A1 (t : A0)) := by
            simp only [map_mul]; ring
        _ = algebraMap A0 A1 ((u : A0) * (t' * a)) := by
            rw [h2]; simp only [map_mul]; ring
        _ = algebraMap A0 A1 ((u : A0) * (c' * algebraMap ℤ A0 g)) := by rw [hu]
        _ = algebraMap ℤ A1 g * algebraMap A0 A1 ((u : A0) * c') := by
            rw [IsScalarTower.algebraMap_apply ℤ A0 A1]
            simp only [map_mul]; ring
  have hp1p : q1.under ℤ = p := by
    rw [hp, hq0, Ideal.under, Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  let R1 := Localization.AtPrime q1
  let := Localization.AtPrime.algebraOfLiesOver (q1.under ℤ) q1
  rw [Algebra.isUnramifiedAt_iff_map_eq ℤ (q1.under ℤ) q1]
  constructor
  · have hmax : (q1.under ℤ).IsMaximal := Ideal.IsPrime.isMaximal inferInstance (by rw [hp1p]; exact hpne)
    have hq : Finite (ℤ ⧸ q1.under ℤ) :=
      Ideal.finiteQuotientOfFreeOfNeBot (q1.under ℤ) (by rw [hp1p]; exact hpne)
    have hfin : Finite (q1.under ℤ).ResidueField := inferInstance
    have hmf : Module.Finite (q1.under ℤ).ResidueField q1.ResidueField := inferInstance
    have : Algebra.IsAlgebraic (q1.under ℤ).ResidueField q1.ResidueField := inferInstance
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      show algebraMap ℤ R1 z ∈ IsLocalRing.maximalIdeal R1
      rw [IsScalarTower.algebraMap_apply ℤ A1 R1]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R1 q1 _).mpr hz
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q1), Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨S, hS, c, hSc⟩ := hC x hx
      have hgp : g ∈ q1.under ℤ := by
        rw [hp1p, hg]; exact Ideal.mem_span_singleton_self g
      have hS1 : algebraMap A0 A1 S ∉ q1 := hS
      have hu : IsUnit (algebraMap A1 R1 (algebraMap A0 A1 S)) :=
        IsLocalization.map_units R1 (⟨_, hS1⟩ : q1.primeCompl)
      have hmem : algebraMap A1 R1 (algebraMap A0 A1 S) * algebraMap A1 R1 x ∈
          (q1.under ℤ).map (algebraMap ℤ R1) := by
        rw [← map_mul, hSc, map_mul, ← IsScalarTower.algebraMap_apply]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hgp)
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp hmem



theorem child2 (L : Type*) [Field L] [NumberField L]
    (B : Subalgebra ℤ (𝓞 L)) (hB : ∀ x : L, ∃ a b : B, (b : 𝓞 L) ≠ 0 ∧ x * ((b : 𝓞 L) : L) = ((a : 𝓞 L) : L))
    (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥)
    [Algebra.IsUnramifiedAt ℤ (P.comap B.val.toRingHom)] :
    Algebra.IsUnramifiedAt ℤ P := by
  haveI : IsFractionRing B L :=
    { map_units := fun y => by
        refine IsUnit.mk0 _ ?_
        have hy : (y : B) ≠ 0 := nonZeroDivisors.coe_ne_zero y
        have : ((y : B) : 𝓞 L) ≠ 0 := fun h => hy (Subtype.ext h)
        show (((y : B) : 𝓞 L) : L) ≠ 0
        exact_mod_cast this
      surj := fun x => by
        obtain ⟨a, b, hb, h⟩ := hB x
        refine ⟨(a, ⟨b, mem_nonZeroDivisors_of_ne_zero (fun h0 => hb (by rw [h0]; rfl))⟩), h⟩
      exists_of_eq := fun {x y} h => ⟨1, by
        have : ((x : 𝓞 L) : L) = ((y : 𝓞 L) : L) := h
        have : (x : 𝓞 L) = y := by exact_mod_cast this
        simp [Subtype.ext this]⟩ }
  haveI : Module.Finite ℤ B := Module.Finite.of_injective B.val.toLinearMap Subtype.val_injective
  haveI : Algebra.IsUnramifiedAt ℤ (P.comap (algebraMap B (𝓞 L))) :=
    ‹Algebra.IsUnramifiedAt ℤ (P.comap B.val.toRingHom)›
  exact G (A0 := B) (A1 := 𝓞 L) (L := L) (IsFractionRing.injective (𝓞 L) L) P hP


end NFUS

theorem solution (L : Type*) [Field L] [NumberField L]
    (B : Subalgebra ℤ (𝓞 L)) (hB : ∀ x : L, ∃ a b : B, (b : 𝓞 L) ≠ 0 ∧ x * ((b : 𝓞 L) : L) = ((a : 𝓞 L) : L))
    (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥)
    [Algebra.IsUnramifiedAt ℤ (P.comap B.val.toRingHom)] :
    Algebra.IsUnramifiedAt ℤ P :=
  NFUS.child2 L B hB P hP
