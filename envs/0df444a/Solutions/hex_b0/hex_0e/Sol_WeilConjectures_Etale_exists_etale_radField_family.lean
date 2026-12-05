-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_radField_family
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:24:53.466151+00:00
-- url     : https://prove2.me/submissions/2a397180-8914-4daa-a296-506d55c247e6

import Mathlib
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad
import Theorems.hex_0d.hex_d7.Thm_WeilConjectures_Etale_exists_etale_radField
import Theorems.hex_0b.hex_5f.Thm_WeilConjectures_Etale_mem_radField_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_radField_family`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RadField

variable {R : Type*} [CommRing R] {Ω : Type v} [Field Ω]

lemma radField_mono {R' : Type*} [CommRing R'] (φ : R →+* Ω) (φ' : R' →+* Ω) (τ : R →+* R')
    (h : φ'.comp τ = φ) : radField φ ≤ radField φ' := by
  intro x hx
  rw [mem_radField_iff] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, Subfield.closure_mono ?_ hn⟩
  rintro _ ⟨r, rfl⟩
  exact ⟨τ r, by rw [← h]; rfl⟩

end RadField

section Step

variable {A : Type u} [CommRing A] {Ω : Type v} [Field Ω] [Algebra A Ω]

set_option backward.isDefEq.respectTransparency false in

/-- Quasi-finite points become radicial after an étale extension: finite families -/
theorem _root_.solution {ι : Type*} [Finite ι] (C : ι → Type u)
    [∀ i, CommRing (C i)] [∀ i, Algebra A (C i)] [∀ i, Algebra.FiniteType A (C i)]
    [∀ i, Algebra.QuasiFinite A (C i)] (γ : ∀ i, C i →ₐ[A] Ω) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (φ₁ : A₁ →ₐ[A] Ω), ∀ i c, γ i c ∈ radField φ₁.toRingHom := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ T : Finset ι, ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁)
      (_ : Algebra.Etale A A₁) (φ₁ : A₁ →ₐ[A] Ω), ∀ i ∈ T, ∀ c, γ i c ∈ radField φ₁.toRingHom := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨A, inferInstance, inferInstance, inferInstance, Algebra.ofId A Ω, by simp⟩
    | insert j T hjT ih =>
      obtain ⟨A₁, _, _, _, φ₁, h₁⟩ := ih
      let _ : Algebra A₁ Ω := φ₁.toRingHom.toAlgebra
      have : IsScalarTower A A₁ Ω := IsScalarTower.of_algebraMap_eq (fun a ↦ (φ₁.commutes a).symm)
      let γ' : A₁ ⊗[A] C j →ₐ[A₁] Ω :=
        Algebra.TensorProduct.lift (Algebra.ofId A₁ Ω) (γ j) (fun _ _ ↦ .all _ _)
      obtain ⟨A₂, _, _, _, φ₂, h₂⟩ := exists_etale_radField (A := A₁) γ'
      let _ : Algebra A A₂ := ((algebraMap A₁ A₂).comp (algebraMap A A₁)).toAlgebra
      have : IsScalarTower A A₁ A₂ := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
      have : Algebra.Etale A A₂ := Algebra.Etale.comp A A₁ A₂
      let φ₂' : A₂ →ₐ[A] Ω := φ₂.restrictScalars A
      have hmono : radField φ₁.toRingHom ≤ radField φ₂'.toRingHom :=
        radField_mono _ _ (algebraMap A₁ A₂) (by
          ext x
          exact φ₂.commutes x)
      refine ⟨A₂, inferInstance, inferInstance, inferInstance, φ₂', fun i hi c ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have h3 : γ' ((1 : A₁) ⊗ₜ c) = γ i c := by simp [γ']
        have := h₂ ((1 : A₁) ⊗ₜ c)
        rw [h3] at this
        exact this
      · exact hmono (h₁ i hi c)
  obtain ⟨A₁, _, _, _, φ₁, h⟩ := key Finset.univ
  exact ⟨A₁, inferInstance, inferInstance, inferInstance, φ₁, fun i c ↦ h i (Finset.mem_univ i) c⟩

end Step

end WeilConjectures.Etale

end
