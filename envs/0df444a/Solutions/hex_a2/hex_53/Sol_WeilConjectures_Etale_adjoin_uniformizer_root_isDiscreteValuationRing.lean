-- Prove2me | solution 1 for WeilConjectures.Etale.adjoin_uniformizer_root_isDiscreteValuationRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:42.66528+00:00
-- url     : https://prove2.me/submissions/6b3ec52e-14b8-4902-8157-9445282d1329

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.adjoin_uniformizer_root_isDiscreteValuationRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u v

namespace WeilConjectures.Etale

private theorem uniformizer_root_quotient_equiv
    (A : Type u) (L : Type v) [instRingA : CommRing A] [instDomainA : IsDomain A]
    [instDvrA : IsDiscreteValuationRing A] [instFieldL : Field L] [instAlgebraAL : Algebra A L]
    [instFaithful : FaithfulSMul A L]
    (π : A) (hπ : Irreducible π) (n : ℕ) (hn : n ≠ 0)
    (θ : L) (hθ : θ ^ n = algebraMap A L π) :
    let B := Algebra.adjoin A ({θ} : Set L)
    let t : B := ⟨θ, Algebra.subset_adjoin (Set.mem_singleton θ)⟩
    Nonempty (B ⧸ Ideal.span {t} ≃+* A ⧸ IsLocalRing.maximalIdeal A) := by
  intro B t
  have htPow : t ^ n = algebraMap A B π := Subtype.ext hθ
  have htIntegral : IsIntegral A θ := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    rw [hθ]
    exact isIntegral_algebraMap
  let finiteB : Module.Finite A B := Algebra.finite_adjoin_simple_of_isIntegral htIntegral
  have integralB : Algebra.IsIntegral A B := inferInstance
  have hπmem : π ∈ IsLocalRing.maximalIdeal A := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton π)
  let J : Ideal B := Ideal.span {t}
  have ht0 : Ideal.Quotient.mk J t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
  let φ : A →+* B ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap A B)
  have hsurj : Function.Surjective φ := by
    have htop : Algebra.adjoin A (((↑) : B → L) ⁻¹' ({θ} : Set L)) = ⊤ :=
      Algebra.adjoin_adjoin_coe_preimage
    have hpre : (((↑) : B → L) ⁻¹' ({θ} : Set L)) = {t} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
    rw [hpre] at htop
    have hmap := AlgHom.map_adjoin (Ideal.Quotient.mkₐ A J) ({t} : Set B)
    rw [htop, Set.image_singleton, Ideal.Quotient.mkₐ_eq_mk, ht0] at hmap
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : Ideal.Quotient.mkₐ A J x ∈ Algebra.adjoin A ({0} : Set (B ⧸ J)) := by
      rw [← hmap]
      exact Subalgebra.mem_map.mpr ⟨x, Algebra.mem_top, rfl⟩
    have hbot : Algebra.adjoin A ({0} : Set (B ⧸ J)) ≤ ⊥ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Subalgebra.zero_mem _))
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hbot hx)
    exact ⟨a, ha⟩
  have hker : RingHom.ker (algebraMap A B) ≤ IsLocalRing.maximalIdeal A := by
    intro x hx
    have hx0 : algebraMap A B x = 0 := hx
    have hxL : algebraMap A L x = 0 := congrArg Subtype.val hx0
    have hxz : x = 0 :=
      FaithfulSMul.algebraMap_injective A L (hxL.trans (map_zero (algebraMap A L)).symm)
    rw [hxz]
    exact Ideal.zero_mem _
  have hJne : J ≠ ⊤ := by
    obtain ⟨Q, hQmax, hQ⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (IsLocalRing.maximalIdeal A) hker
    have hπQ : algebraMap A B π ∈ Q := by
      rw [← Ideal.mem_comap, hQ]
      exact hπmem
    have htQ : t ∈ Q := hQmax.isPrime.mem_of_pow_mem n (htPow.symm ▸ hπQ)
    intro hJ
    apply hQmax.ne_top
    rw [eq_top_iff, ← hJ]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htQ)
  have hkerφ : RingHom.ker φ = IsLocalRing.maximalIdeal A := by
    apply le_antisymm
    · apply IsLocalRing.le_maximalIdeal
      intro h
      apply hJne
      have h1 : (1 : A) ∈ RingHom.ker φ := h ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact (Ideal.Quotient.zero_eq_one_iff (I := J)).mp h1.symm
    · rw [hπ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        RingHom.mem_ker]
      change Ideal.Quotient.mk J (algebraMap A B π) = 0
      rw [← htPow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_of_mem J (Ideal.subset_span (Set.mem_singleton t)) n
        (Nat.pos_of_ne_zero hn)
  exact ⟨((RingHom.quotientKerEquivOfSurjective hsurj).symm).trans (Ideal.quotEquivOfEq hkerφ)⟩

/-- Adjoining an n-th root of a uniformizer gives a discrete valuation ring -/
theorem _root_.solution
    (A : Type u) (L : Type v) [instRingA : CommRing A] [instDomainA : IsDomain A]
    [instDvrA : IsDiscreteValuationRing A] [instFieldL : Field L] [instAlgebraAL : Algebra A L]
    [instFaithful : FaithfulSMul A L]
    (π : A) (hπ : Irreducible π) (n : ℕ) (hn : n ≠ 0)
    (θ : L) (hθ : θ ^ n = algebraMap A L π) :
    let B := Algebra.adjoin A ({θ} : Set L)
    let t : B := ⟨θ, Algebra.subset_adjoin (Set.mem_singleton θ)⟩
    ∃ h : IsDiscreteValuationRing B,
      letI valuationB : IsDiscreteValuationRing B := h
      Irreducible t ∧
      (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
        (IsLocalRing.maximalIdeal B) ^ n := by
  let B := Algebra.adjoin A ({θ} : Set L)
  let t : B := ⟨θ, Algebra.subset_adjoin (Set.mem_singleton θ)⟩
  have htPow : t ^ n = algebraMap A B π := by
    apply Subtype.ext
    exact hθ
  have htIntegral : IsIntegral A θ := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    rw [hθ]
    exact isIntegral_algebraMap
  let finiteB : Module.Finite A B := Algebra.finite_adjoin_simple_of_isIntegral htIntegral
  let noetherianB : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  let integralB : Algebra.IsIntegral A B := inferInstance
  let J : Ideal B := Ideal.span {t}
  let fieldResidue : Field (A ⧸ IsLocalRing.maximalIdeal A) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal A)
  obtain ⟨e⟩ := uniformizer_root_quotient_equiv A L π hπ n hn θ hθ
  have hJmax : J.IsMaximal :=
    Ideal.Quotient.maximal_of_isField J
      (MulEquiv.isField (Field.toIsField (A ⧸ IsLocalRing.maximalIdeal A)) e.toMulEquiv)
  have hπmem : π ∈ IsLocalRing.maximalIdeal A := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton π)
  have hUnique : ∀ M : Ideal B, M.IsMaximal → M = J := by
    intro M hM
    let maximalM : M.IsMaximal := hM
    have hcon : M.comap (algebraMap A B) = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
    have hπM : algebraMap A B π ∈ M := by
      change π ∈ M.comap (algebraMap A B)
      rw [hcon]
      exact hπmem
    have htM : t ∈ M := hM.isPrime.mem_of_pow_mem n (htPow.symm ▸ hπM)
    have hJM : J ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htM)
    exact (hJmax.eq_of_le hM.ne_top hJM).symm
  let localB : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨J, hJmax, hUnique⟩
  have hmax : IsLocalRing.maximalIdeal B = J := (IsLocalRing.eq_maximalIdeal hJmax).symm
  have htne : t ≠ 0 := by
    intro ht
    have hzero : θ = 0 := congrArg Subtype.val ht
    have hzeroπ : algebraMap A L π = 0 := by rw [← hθ, hzero, zero_pow (hn)]
    exact hπ.ne_zero ((FaithfulSMul.algebraMap_injective A L) (hzeroπ.trans (map_zero (algebraMap A L)).symm))
  have hnotField : ¬ IsField B := by
    intro hf
    have hbot : IsLocalRing.maximalIdeal B = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    have htbot : t ∈ (⊥ : Ideal B) := by
      rw [← hbot, hmax]
      exact Ideal.subset_span (Set.mem_singleton t)
    exact htne (Ideal.mem_bot.mp htbot)
  have hprincipal : (IsLocalRing.maximalIdeal B).IsPrincipal := by
    rw [hmax]
    infer_instance
  let valuationB : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B hnotField).out 0 4).mpr hprincipal
  have hirr : Irreducible t :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal t htne hmax
  refine ⟨valuationB, hirr, ?_⟩
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, ← htPow,
    ← Ideal.span_singleton_pow, hmax]

end WeilConjectures.Etale
end

end
