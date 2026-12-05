-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.quot_alg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:39.230459+00:00
-- url     : https://prove2.me/submissions/1de09af3-6a41-4fa0-a7a9-8bafa04785c5

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.quot_alg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace WeilConjectures.CurveTrace.Nonreduced

/-- Localization of $B\otimes_RR/I$ at a prime over the maximal ideal of a local $B$ -/
theorem _root_.solution {R : Type u} [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [Algebra R B]
    (I : Ideal R) (𝔮 : Ideal (B ⊗[R] (R ⧸ I))) [𝔮.IsPrime]
    (hc : 𝔮.comap (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := R ⧸ I)).toRingHom =
      IsLocalRing.maximalIdeal B) :
    ∃ e : Localization.AtPrime 𝔮 ≃+* (B ⧸ I.map (algebraMap R B)),
      ∀ s : B, e (algebraMap (B ⊗[R] (R ⧸ I)) (Localization.AtPrime 𝔮) (s ⊗ₜ[R] 1)) =
        Ideal.Quotient.mk _ s := by
  let ψ := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  have hψ : ∀ s : B, ψ (Ideal.Quotient.mk _ s) = s ⊗ₜ[R] 1 := fun s =>
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk B I s
  have hunits : 𝔮.primeCompl ≤ IsUnit.submonoid (B ⊗[R] (R ⧸ I)) := by
    intro t ht
    obtain ⟨q, rfl⟩ := ψ.surjective t
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [hψ] at ht ⊢
    have hs : s ∉ IsLocalRing.maximalIdeal B := by
      rw [← hc]
      exact ht
    have hu : IsUnit s := by
      by_contra hn
      exact hs ((IsLocalRing.mem_maximalIdeal s).mpr hn)
    exact hu.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := R ⧸ I))
  let a := IsLocalization.atUnits (B ⊗[R] (R ⧸ I)) 𝔮.primeCompl (S := Localization.AtPrime 𝔮) hunits
  refine ⟨a.symm.toRingEquiv.trans ψ.symm.toRingEquiv, fun s => ?_⟩
  have h1 : a.symm (algebraMap (B ⊗[R] (R ⧸ I)) (Localization.AtPrime 𝔮) (s ⊗ₜ[R] 1)) = s ⊗ₜ[R] 1 := by
    rw [AlgEquiv.symm_apply_eq]
    exact (a.commutes _).symm
  show ψ.symm (a.symm (algebraMap (B ⊗[R] (R ⧸ I)) (Localization.AtPrime 𝔮) (s ⊗ₜ[R] 1))) = _
  rw [h1, ← hψ s, AlgEquiv.symm_apply_apply]

end WeilConjectures.CurveTrace.Nonreduced

end
