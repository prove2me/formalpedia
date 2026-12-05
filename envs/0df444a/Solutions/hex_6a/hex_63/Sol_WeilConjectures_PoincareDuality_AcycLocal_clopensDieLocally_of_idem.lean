-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.clopensDieLocally_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:15.188538+00:00
-- url     : https://prove2.me/submissions/d7eebe63-635e-414e-94b2-7b68605fbacc

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.clopensDieLocally_of_idem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

attribute [instance] EtNbhd.etale

section Local

variable {A : Type}
  [CommRing A]
  {K : Type}
  [Field K]
  (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}}
  (f : X ⟶ Spec (.of A))
  {Ω : Type}
  [Field Ω]
  (a : Spec (.of Ω) ⟶ X)

end Local

section Clopen

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

lemma fibMap_eq' {U U'' : Scheme.{0}} (g : U ⟶ Spec (.of A)) (w : U'' ⟶ U) :
    fibMap t g w = fibMap' t g (w ≫ g) w rfl := rfl

lemma preimage_fibMap'_comp {U U₁ U₂ : Scheme.{0}} (g : U ⟶ Spec (.of A))
    (g₁ : U₁ ⟶ Spec (.of A)) (g₂ : U₂ ⟶ Spec (.of A)) (w : U₁ ⟶ U) (w₁ : U₂ ⟶ U₁)
    (h : g₁ = w ≫ g) (h₁ : g₂ = w₁ ≫ g₁) (C : Set (fib t g)) :
    (fibMap' t g g₂ (w₁ ≫ w) (by rw [h₁, h, Category.assoc])) ⁻¹' C =
      (fibMap' t g₁ g₂ w₁ h₁) ⁻¹' ((fibMap' t g g₁ w h) ⁻¹' C) := by
  rw [← fibMap'_comp t g g₁ g₂ w w₁ h h₁]
  rfl

lemma exists_idempotent_basicOpen {X : Scheme.{0}} [IsAffine X] (C : Set X) (hC : IsClopen C) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧ (X.basicOpen e : Set X) = C := by
  let φ := X.isoSpec
  let C' : Set (Spec Γ(X, ⊤)) := φ.inv ⁻¹' C
  have hC' : IsClopen C' := hC.preimage φ.inv.continuous
  let e := (PrimeSpectrum.isIdempotentElemEquivClopens (R := Γ(X, ⊤))).symm ⟨C', hC'⟩
  refine ⟨e.1, e.2, ?_⟩
  have hb : (PrimeSpectrum.basicOpen e.1 : Set (PrimeSpectrum Γ(X, ⊤))) = C' := by
    rw [show PrimeSpectrum.basicOpen e.1 = _ from
      PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm (R := Γ(X, ⊤)) ⟨C', hC'⟩]
    rfl
  have h1 := congrArg (fun U : X.Opens ↦ (U : Set X)) (Scheme.toSpecΓ_preimage_basicOpen X e.1)
  rw [← h1]
  change X.toSpecΓ ⁻¹' (PrimeSpectrum.basicOpen e.1 : Set (PrimeSpectrum Γ(X, ⊤))) = C
  rw [hb]
  ext x
  change φ.inv (X.toSpecΓ x) ∈ C ↔ x ∈ C
  rw [show φ.inv (X.toSpecΓ x) = x by
    rw [← Scheme.Hom.comp_apply, show X.toSpecΓ = φ.hom from rfl, Iso.hom_inv_id]; rfl]

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

/-- Clopen subsets die locally if idempotents do -/
theorem _root_.solution (h : IdemDiesLocally t f a) : ClopensDieLocally t f a := by
  intro N n C hC

  obtain ⟨R, j, _, ⟨y₀, hy₀⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := N.l.base default) (U := ⊤) trivial
  have hr : Set.range N.l.base ⊆ Set.range j.base := by
    rintro _ ⟨b, rfl⟩
    rw [Subsingleton.elim b default]
    exact ⟨y₀, hy₀⟩
  let y' : Spec (.of Ω) ⟶ Spec R := IsOpenImmersion.lift j N.l hr
  have hy' : y' ≫ j = N.l := IsOpenImmersion.lift_fac j N.l hr
  let N₁ : EtNbhd a := ⟨Spec R, j ≫ N.u, inferInstance, y', by rw [← Category.assoc, hy', N.fac]⟩
  have hN₁ : N₁.u ≫ f = j ≫ N.u ≫ f := by simp [N₁]
  let C₁ : Fin n → Set (fib t (N₁.u ≫ f)) :=
    fun i ↦ (fibMap' t (N.u ≫ f) (N₁.u ≫ f) j hN₁) ⁻¹' C i
  have hC₁ : ∀ i, IsClopen (C₁ i) := fun i ↦ (hC i).preimage (Scheme.Hom.continuous _)
  have hA₁ : IsAffine N₁.U := inferInstanceAs (IsAffine (Spec R))
  have : IsAffine (fib t (N₁.u ≫ f)) := inferInstanceAs (IsAffine (pullback _ _))
  choose e he hbe using fun i ↦ exists_idempotent_basicOpen (C₁ i) (hC₁ i)
  obtain ⟨U', w₁, hw₁, l'', hl'', hres⟩ := h N₁ hA₁ n e he
  refine ⟨U', w₁ ≫ j, inferInstance, l'', by rw [← Category.assoc, hl'', hy'], fun i ↦ ?_⟩
  have hres' : ∀ (g'' : U' ⟶ Spec (.of A)) (hg : g'' = w₁ ≫ N₁.u ≫ f),
      (fibMap' t (N₁.u ≫ f) g'' w₁ hg) ⁻¹' C₁ i = ∅ ∨
        (fibMap' t (N₁.u ≫ f) g'' w₁ hg) ⁻¹' C₁ i = Set.univ := by
    rintro g'' rfl
    rw [← hbe i, ← fibMap_eq']
    change SetLike.coe (fibMap t (N₁.u ≫ f) w₁ ⁻¹ᵁ (fib t (N₁.u ≫ f)).basicOpen (e i)) = ∅ ∨
      SetLike.coe (fibMap t (N₁.u ≫ f) w₁ ⁻¹ᵁ (fib t (N₁.u ≫ f)).basicOpen (e i)) = Set.univ
    rw [Scheme.preimage_basicOpen_top]
    rcases hres i with h0 | h1
    · left; rw [h0, Scheme.basicOpen_zero]; rfl
    · right; rw [h1, Scheme.basicOpen_one]; rfl
  rw [fibMap_eq', preimage_fibMap'_comp t (N.u ≫ f) (N₁.u ≫ f) ((w₁ ≫ j) ≫ N.u ≫ f) j w₁ hN₁
    (by simp [N₁])]
  exact hres' _ _

end Clopen

section Milnor

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))

variable {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Y)

end Milnor

section Kummer

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X)

end Kummer

end WeilConjectures.PoincareDuality.AcycLocal
end

end
