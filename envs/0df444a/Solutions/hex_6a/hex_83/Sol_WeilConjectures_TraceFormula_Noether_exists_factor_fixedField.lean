-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Noether.exists_factor_fixedField
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:11.819045+00:00
-- url     : https://prove2.me/submissions/990b948e-116a-4ea0-8965-4065762800f0

import Mathlib
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Noether.exists_factor_fixedField`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Noether

/-- A point fixed by a field endomorphism factors through the spectrum of the fixed field -/
theorem _root_.solution {K : Type} [Field K] (φ : K →+* K) {X : Scheme.{0}}
    (x : Spec (.of K) ⟶ X) (hx : Spec.map (CommRingCat.ofHom φ) ≫ x = x) :
    ∃ y : Spec (.of (fixedField φ)) ⟶ X,
      Spec.map (CommRingCat.ofHom (fixedField φ).subtype) ≫ y = x := by
  let 𝒰 := X.affineCover
  let i := 𝒰.idx (x (IsLocalRing.closedPoint K))
  have hrange : Set.range x ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map x.continuous).mem_open
      (𝒰.f i).opensRange.2 (𝒰.covers (x (IsLocalRing.closedPoint K)))
  let l := IsOpenImmersion.lift (𝒰.f i) x hrange
  have hl : l ≫ 𝒰.f i = x := IsOpenImmersion.lift_fac _ _ _
  have hlφ : Spec.map (CommRingCat.ofHom φ) ≫ l = l := by
    rw [← cancel_mono (𝒰.f i), Category.assoc, hl, hx]
  let ψ : Γ(𝒰.X i, ⊤) ⟶ CommRingCat.of K := Spec.preimage (l ≫ (𝒰.X i).isoSpec.hom)
  have hψ : Spec.map ψ = l ≫ (𝒰.X i).isoSpec.hom := Spec.map_preimage _
  have hψφ : ψ ≫ CommRingCat.ofHom φ = ψ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ← Category.assoc, hlφ]
  have hfix : ∀ a, ψ.hom a ∈ fixedField φ := fun a ↦ by
    rw [mem_fixedField]
    exact congrArg (fun g : Γ(𝒰.X i, ⊤) ⟶ CommRingCat.of K ↦ g.hom a) hψφ
  let ψ0 : Γ(𝒰.X i, ⊤) →+* K := ψ.hom
  let ψ' : Γ(𝒰.X i, ⊤) ⟶ CommRingCat.of (fixedField φ) :=
    CommRingCat.ofHom (R := Γ(𝒰.X i, ⊤)) (ψ0.codRestrict (fixedField φ) hfix)
  refine ⟨Spec.map ψ' ≫ (𝒰.X i).isoSpec.inv ≫ 𝒰.f i, ?_⟩
  have : ψ' ≫ CommRingCat.ofHom (fixedField φ).subtype = ψ := rfl
  rw [← Category.assoc, ← Spec.map_comp, this, hψ, Category.assoc, Iso.hom_inv_id_assoc, hl]

variable {k K : Type} [Field k] [Field K] [Algebra k K] (φ : K →+* K)
  (hφ : ∀ a : k, φ (algebraMap k K a) = algebraMap k K a)

end WeilConjectures.TraceFormula.Noether
end

end
