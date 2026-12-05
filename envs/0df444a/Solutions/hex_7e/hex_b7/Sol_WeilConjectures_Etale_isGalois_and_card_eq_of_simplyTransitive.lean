-- Prove2me | solution 1 for WeilConjectures.Etale.isGalois_and_card_eq_of_simplyTransitive
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:49.485191+00:00
-- url     : https://prove2.me/submissions/5c3a3371-c93e-4580-92f2-133aed839740

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isGalois_and_card_eq_of_simplyTransitive`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

namespace WeilConjectures.Etale

/-- A simply transitive group of automorphisms gives a Galois extension -/
theorem _root_.solution
    (S K E L Ω : Type) [CommRing S] [IsDomain S] [Field K] [Algebra S K] [IsFractionRing S K]
    [CommRing E] [IsDomain E] [Algebra S E] [Algebra.IsIntegral S E]
    [Field L] [Algebra E L] [IsFractionRing E L] [Algebra S L] [IsScalarTower S E L]
    [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra S Ω] [IsScalarTower S K Ω]
    (G : Type*) [Group G] [Finite G] (τ : G →* (E ≃ₐ[S] E)) (φ₀ : E →ₐ[S] Ω)
    (hst : ∀ ψ : E →ₐ[S] Ω, ∃! g : G, ψ = φ₀.comp (τ g).toAlgHom) :
    IsGalois K L ∧ Nat.card G = Module.finrank K L := by
  classical

  have hG : Nat.card G = Nat.card (E →ₐ[S] Ω) := by
    refine Nat.card_eq_of_bijective (fun g ↦ φ₀.comp (τ g).toAlgHom) ⟨fun g h hgh ↦ ?_, fun ψ ↦ ?_⟩
    · obtain ⟨k, -, hk⟩ := hst (φ₀.comp (τ g).toAlgHom)
      exact (hk g rfl).trans (hk h hgh).symm
    · obtain ⟨g, hg, -⟩ := hst ψ
      exact ⟨g, hg.symm⟩

  have hres : Nat.card (L →ₐ[K] Ω) ≤ Nat.card (E →ₐ[S] Ω) := by
    haveI : Finite (E →ₐ[S] Ω) := Finite.of_surjective (fun g : G ↦ φ₀.comp (τ g).toAlgHom)
      (fun ψ ↦ by obtain ⟨g, hg, -⟩ := hst ψ; exact ⟨g, hg.symm⟩)
    refine Nat.card_le_card_of_injective
      (fun χ ↦ ((χ.restrictScalars S).comp (IsScalarTower.toAlgHom S E L))) fun χ χ' h ↦ ?_
    have h' : (χ : L →+* Ω).comp (algebraMap E L) = (χ' : L →+* Ω).comp (algebraMap E L) := by
      ext x
      exact AlgHom.congr_fun h x
    exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (nonZeroDivisors E) h')

  let ρ : G →* (L ≃ₐ[K] L) := (IsFractionRing.fieldEquivOfAlgEquivHom K L).comp τ
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hτ : τ g = 1 := by
      ext x
      have := congrArg (fun σ : L ≃ₐ[K] L ↦ σ (algebraMap E L x)) hg
      simp only [ρ, MonoidHom.coe_comp, Function.comp_apply,
        IsFractionRing.fieldEquivOfAlgEquivHom_apply,
        IsFractionRing.fieldEquivOfAlgEquiv_algebraMap, AlgEquiv.one_apply] at this
      exact (IsFractionRing.injective E L) this
    obtain ⟨k, -, hk⟩ := hst φ₀
    have h1 : (1 : G) = k := hk 1 (by show φ₀ = φ₀.comp (τ 1).toAlgHom; rw [map_one]; rfl)
    have h2 : g = k := hk g (by show φ₀ = φ₀.comp (τ g).toAlgHom; rw [hτ]; rfl)
    exact h2.trans h1.symm
  have hAut : Nat.card G ≤ Nat.card (L ≃ₐ[K] L) := Nat.card_le_card_of_injective ρ hρ
  have hHom : Nat.card (L →ₐ[K] Ω) = Module.finrank K L := by
    rw [Nat.card_eq_fintype_card, AlgHom.card]
  have hle : Nat.card (L ≃ₐ[K] L) ≤ Module.finrank K L := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have heq : Nat.card G = Module.finrank K L := by omega
  refine ⟨IsGalois.of_card_aut_eq_finrank K L (by omega), heq⟩

end WeilConjectures.Etale
end

end
