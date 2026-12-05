-- Prove2me | solution 1 for DerivedCategory.comp_eq_zero_of_isGE_of_isLE_of_ext
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:32:49.39672+00:00
-- url     : https://prove2.me/submissions/b2afcd68-6743-4344-bbcd-1f1fd6c086cf

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `DerivedCategory.comp_eq_zero_of_isGE_of_isLE_of_ext`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace DerivedCategory.HLt1

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

theorem kill_conj {U V V₀ V₁ W : DerivedCategory C} {φ : V₀ ⟶ V₁}
    (hφ : ∀ x : U ⟶ V₀, x ≫ φ = 0) (a : V ⟶ V₀) (b : V₁ ⟶ W) :
    ∀ x : U ⟶ V, x ≫ (a ≫ φ ≫ b) = 0 := by
  intro x
  rw [← Category.assoc, ← Category.assoc, hφ (x ≫ a), zero_comp]

theorem kill_iso {U U' V V' : DerivedCategory C} {φ : V ⟶ V'} (e : U' ≅ U)
    (hφ : ∀ x : U ⟶ V, x ≫ φ = 0) : ∀ x : U' ⟶ V, x ≫ φ = 0 := by
  intro x
  calc x ≫ φ = e.hom ≫ ((e.inv ≫ x) ≫ φ) := by simp
    _ = 0 := by rw [hφ, comp_zero]

theorem kill_shift {U V V' : DerivedCategory C} {φ : V ⟶ V'} (n : ℤ)
    (hφ : ∀ x : U ⟶ V, x ≫ φ = 0) : ∀ x : U⟦n⟧ ⟶ V⟦n⟧, x ≫ φ⟦n⟧' = 0 := by
  intro x
  obtain ⟨x₀, rfl⟩ := (shiftFunctor (DerivedCategory C) n).map_surjective x
  rw [← Functor.map_comp, hφ, Functor.map_zero]

theorem kill_of_shift {U V V' : DerivedCategory C} {φ : V ⟶ V'} (n : ℤ)
    (hφ : ∀ x : U⟦n⟧ ⟶ V⟦n⟧, x ≫ φ⟦n⟧' = 0) : ∀ x : U ⟶ V, x ≫ φ = 0 := by
  intro x
  apply (shiftFunctor (DerivedCategory C) n).map_injective
  rw [Functor.map_comp, Functor.map_zero, hφ]

end DerivedCategory.HLt1

open DerivedCategory.HLt1 in
open DerivedCategory in

/-- Vanishing of maps into an object concentrated in one degree -/
theorem _root_.solution
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C] [HasExt.{w} C]
    {Y Y' : DerivedCategory C} (f : Y ⟶ Y') (q : ℕ) [Y.IsGE q] [Y.IsLE q] [Y'.IsGE q]
    [Y'.IsLE q] (Z : C) (r : ℕ)
    (h : ∀ p : ℕ, p + q = r → ∀ x : Ext.{w} Z ((homologyFunctor C q).obj Y) p,
      x.comp (Ext.mk₀ ((homologyFunctor C q).map f)) (add_zero p) = 0) :
    ∀ x : ((singleFunctor C 0).obj Z)⟦-(r : ℤ)⟧ ⟶ Y, x ≫ f = 0 := by
  let H := homologyFunctor C (q : ℤ)
  let S := singleFunctor C (q : ℤ)
  let S₀ := singleFunctor C 0
  obtain ⟨B, ⟨α⟩⟩ := Y.exists_iso_singleFunctor_obj_of_isGE_of_isLE (q : ℤ)
  obtain ⟨B', ⟨α'⟩⟩ := Y'.exists_iso_singleFunctor_obj_of_isGE_of_isLE (q : ℤ)

  let g₀ : B ⟶ B' := S.preimage (α.inv ≫ f ≫ α'.hom)
  have hg₀ : S.map g₀ = α.inv ≫ f ≫ α'.hom := S.map_preimage _

  let c := singleFunctorCompHomologyFunctorIso C (q : ℤ)
  let u : B ⟶ H.obj Y := c.inv.app B ≫ H.map α.inv
  let v : H.obj Y' ⟶ B' := H.map α'.hom ≫ c.hom.app B'
  have hg₀' : g₀ = u ≫ H.map f ≫ v := by
    have hn := c.hom.naturality g₀
    simp only [Functor.comp_map, Functor.id_map] at hn
    have hn' : g₀ = c.inv.app B ≫ H.map (S.map g₀) ≫ c.hom.app B' := by
      rw [hn, Iso.inv_hom_id_app_assoc]
    rw [hn', hg₀, H.map_comp, H.map_comp]
    simp only [u, v, Category.assoc]
  rcases lt_or_ge r q with hrq | hrq
  ·
    intro x
    have : ((S₀.obj Z)⟦-(r : ℤ)⟧).IsLE (r : ℤ) :=
      TStructure.t.isLE_shift (S₀.obj Z) 0 (-(r : ℤ)) (r : ℤ) (by omega)
    rw [TStructure.t.zero x (r : ℤ) (q : ℤ) (by exact_mod_cast hrq), zero_comp]
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, r = p + q := ⟨r - q, by omega⟩

    have hH : ∀ w : S₀.obj Z ⟶ (S₀.obj (H.obj Y))⟦(p : ℤ)⟧,
        w ≫ (S₀.map (H.map f))⟦(p : ℤ)⟧' = 0 := by
      intro w
      have h2 := congrArg Ext.hom (h p rfl (Ext.homEquiv.symm w))
      rw [Ext.comp_hom, Ext.mk₀_hom, Ext.zero_hom, ShiftedHom.comp_mk₀] at h2
      simpa using h2
    have hB : ∀ w : S₀.obj Z ⟶ (S₀.obj B)⟦(p : ℤ)⟧, w ≫ (S₀.map g₀)⟦(p : ℤ)⟧' = 0 := by
      have e : (S₀.map g₀)⟦(p : ℤ)⟧' = (S₀.map u)⟦(p : ℤ)⟧' ≫
          (S₀.map (H.map f))⟦(p : ℤ)⟧' ≫ (S₀.map v)⟦(p : ℤ)⟧' := by
        rw [hg₀']; simp only [Functor.map_comp]
      rw [e]
      exact kill_conj hH ((S₀.map u)⟦(p : ℤ)⟧') ((S₀.map v)⟦(p : ℤ)⟧')

    have hB' : ∀ w : (S₀.obj Z)⟦-(p : ℤ)⟧ ⟶ S₀.obj B, w ≫ S₀.map g₀ = 0 :=
      kill_of_shift (p : ℤ) (kill_iso ((shiftFunctorCompIsoId _ (-(p : ℤ)) (p : ℤ)
        (by omega)).app (S₀.obj Z)) hB)

    let σ := (singleFunctors C).shiftIso (-(q : ℤ)) (q : ℤ) 0 (by omega)
    have hS : S.map g₀ = σ.inv.app B ≫ (S₀.map g₀)⟦-(q : ℤ)⟧' ≫ σ.hom.app B' := by
      have := σ.hom.naturality g₀
      simp only [Functor.comp_map] at this
      rw [this, Iso.inv_hom_id_app_assoc]
    have hq : ∀ w : ((S₀.obj Z)⟦-(p : ℤ)⟧)⟦-(q : ℤ)⟧ ⟶ (S₀.obj B)⟦-(q : ℤ)⟧,
        w ≫ (S₀.map g₀)⟦-(q : ℤ)⟧' = 0 := kill_shift (-(q : ℤ)) hB'
    have hq' : ∀ w : (S₀.obj Z)⟦-((p + q : ℕ) : ℤ)⟧ ⟶ (S₀.obj B)⟦-(q : ℤ)⟧,
        w ≫ (S₀.map g₀)⟦-(q : ℤ)⟧' = 0 :=
      kill_iso ((shiftFunctorAdd' _ (-(p : ℤ)) (-(q : ℤ)) (-((p + q : ℕ) : ℤ))
        (by push_cast; ring)).app (S₀.obj Z)) hq
    have hf : f = α.hom ≫ S.map g₀ ≫ α'.inv := by rw [hg₀]; simp
    intro x
    rw [hf, hS]
    have := kill_conj hq' (α.hom ≫ σ.inv.app B) (σ.hom.app B' ≫ α'.inv) x
    simpa only [Category.assoc] using this

end
