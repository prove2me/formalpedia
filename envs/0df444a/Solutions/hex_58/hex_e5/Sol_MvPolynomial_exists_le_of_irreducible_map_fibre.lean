-- Prove2me | solution 1 for MvPolynomial.exists_le_of_irreducible_map_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:01.15216+00:00
-- url     : https://prove2.me/submissions/057253c8-e2a6-4744-b046-92c4f4a8c2b2

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `MvPolynomial.exists_le_of_irreducible_map_fibre`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private lemma q16oich_clear {R : Type} [CommRing R] [IsDomain R] (σ : Type)
    (h : MvPolynomial σ (FractionRing R)) :
    ∃ (h' : MvPolynomial σ R) (b : R), b ≠ 0 ∧
      h * MvPolynomial.C (algebraMap R (FractionRing R) b) = MvPolynomial.map (algebraMap R _) h' := by
  obtain ⟨⟨h', ⟨_, ⟨b, hb, rfl⟩⟩⟩, hh⟩ :=
    IsLocalization.surj ((nonZeroDivisors R).map (MvPolynomial.C (σ := σ))) h
  refine ⟨h', b, nonZeroDivisors.ne_zero hb, ?_⟩
  simpa [MvPolynomial.map_C] using hh

/-- Fibres of a hypersurface with absolutely irreducible equation -/
theorem _root_.solution
    {A : Type} [CommRing A] [IsDomain A] {σ : Type} (P : MvPolynomial σ A)
    (I : Ideal (MvPolynomial σ A)) (a c : A)
    (hsat : ∀ Q ∈ I, MvPolynomial.C a * Q ∈ Ideal.span {P}) (hPI : P ∈ I)
    (hc : ∀ (E : Type) [Field E] (φ : A →+* E), φ c ≠ 0 → Irreducible (MvPolynomial.map φ P))
    (p : PrimeSpectrum A) (hp : a * c ∉ p.asIdeal) :
    ∃ 𝔮 : PrimeSpectrum (MvPolynomial σ A), I ≤ 𝔮.asIdeal ∧
      PrimeSpectrum.comap (MvPolynomial.C : A →+* MvPolynomial σ A) 𝔮 = p ∧
      ∀ Q : PrimeSpectrum (MvPolynomial σ A), I ≤ Q.asIdeal →
        PrimeSpectrum.comap (MvPolynomial.C : A →+* MvPolynomial σ A) Q = p → 𝔮 ≤ Q := by
  classical
  have hpa : a ∉ p.asIdeal := fun h => hp (p.asIdeal.mul_mem_right c h)
  have hpc : c ∉ p.asIdeal := fun h => hp (p.asIdeal.mul_mem_left a h)
  let φ : A →+* FractionRing (A ⧸ p.asIdeal) :=
    (algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp (Ideal.Quotient.mk p.asIdeal)
  have hφ : ∀ x, φ x = 0 ↔ x ∈ p.asIdeal := by
    intro x
    simp only [φ, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hirr := hc _ φ (fun h => hpc ((hφ c).mp h))
  have hprime : Prime (MvPolynomial.map φ P) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hIsP : (Ideal.span {MvPolynomial.map φ P}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  let 𝔮 : PrimeSpectrum (MvPolynomial σ A) :=
    ⟨(Ideal.span {MvPolynomial.map φ P}).comap (MvPolynomial.map φ), Ideal.comap_isPrime _ _⟩
  have hunit : ∀ x, x ∉ p.asIdeal → IsUnit (MvPolynomial.C (σ := σ) (φ x)) := fun x hx =>
    (IsUnit.mk0 _ (fun h => hx ((hφ x).mp h))).map MvPolynomial.C
  refine ⟨𝔮, ?_, ?_, ?_⟩
  · intro Q hQ
    show MvPolynomial.map φ Q ∈ Ideal.span {MvPolynomial.map φ P}
    have h := hsat Q hQ
    rw [Ideal.mem_span_singleton] at h ⊢
    obtain ⟨k, hk⟩ := h
    have : MvPolynomial.C (φ a) * MvPolynomial.map φ Q = MvPolynomial.map φ P * MvPolynomial.map φ k := by
      rw [← MvPolynomial.map_C, ← map_mul, hk, map_mul]
    exact (IsUnit.dvd_mul_left (hunit a hpa)).mp ⟨_, this⟩
  · ext x
    show MvPolynomial.map φ (MvPolynomial.C x) ∈ Ideal.span {MvPolynomial.map φ P} ↔ x ∈ p.asIdeal
    rw [MvPolynomial.map_C, Ideal.mem_span_singleton]
    constructor
    · intro h
      by_contra hx
      exact hprime.not_isUnit (isUnit_of_dvd_unit h (hunit x hx))
    · intro hx
      rw [(hφ x).mpr hx, map_zero]
      exact dvd_zero _
  · intro Q hIQ hQp f hf
    have hf' : MvPolynomial.map φ P ∣ MvPolynomial.map φ f := Ideal.mem_span_singleton.mp hf
    obtain ⟨g, hg⟩ := hf'
    obtain ⟨g₁, s₁, hs₁, hg₁⟩ := q16oich_clear σ g
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s₁
    obtain ⟨g₂, rfl⟩ := MvPolynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := p.asIdeal)) g₁
    have hsp : s ∉ p.asIdeal := fun h => hs₁ (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hker : MvPolynomial.C s * f - P * g₂ ∈ RingHom.ker (MvPolynomial.map (σ := σ) φ) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_mul, MvPolynomial.map_C, hg]
      have h2 : MvPolynomial.map φ g₂ = MvPolynomial.map (algebraMap (A ⧸ p.asIdeal) _)
          (MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) g₂) := by
        rw [MvPolynomial.map_map]
      rw [h2, ← hg₁]
      simp only [φ, RingHom.comp_apply]
      ring
    rw [MvPolynomial.ker_map] at hker
    have hφker : RingHom.ker φ = p.asIdeal := Ideal.ext fun x => (hφ x)
    rw [hφker] at hker
    have hpQ : Ideal.map MvPolynomial.C p.asIdeal ≤ Q.asIdeal := by
      rw [Ideal.map_le_iff_le_comap, ← hQp]
      exact le_rfl
    have hsf : MvPolynomial.C s * f ∈ Q.asIdeal := by
      have := Q.asIdeal.add_mem (hpQ hker) (Q.asIdeal.mul_mem_right g₂ (hIQ hPI))
      simpa using this
    rcases Q.isPrime.mem_or_mem hsf with h | h
    · exfalso
      apply hsp
      rw [← hQp]
      exact h
    · exact h

end
