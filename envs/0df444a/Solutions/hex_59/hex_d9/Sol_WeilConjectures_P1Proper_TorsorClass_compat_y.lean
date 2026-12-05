-- Prove2me | solution 1 for WeilConjectures.P1Proper.TorsorClass.compat_y
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:13.286712+00:00
-- url     : https://prove2.me/submissions/6605d82d-4188-4492-bde0-1aa09cfea7fa

import Mathlib
import Definitions.hex_ca.hex_7e.Def_WeilConjectures_P1Proper_TorsorClassGlueHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.TorsorClass.compat_y`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}}

section Pieces

variable [Finite M] {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
  [Injective S.X₂] (e : S.X₁ ≅ LCM X M) (s : ToType (S.X₃.obj.obj (op (topEtale X))))

/-- Compatibility of the local realizations on overlaps -/
theorem _root_.solution (V V' : X.affineOpens) (Y : X.Etale) (a : Y ⟶ Eobj (UV V) (PV hS e s V))
    (b : Y ⟶ Eobj (UV V') (PV hS e s V')) (hab : a ≫ jV hS e s V = b ≫ jV hS e s V') :
    S.X₂.obj.map a.op (RV hS e s V).y = S.X₂.obj.map b.op (RV hS e s V').y := by
  let c := (a ≫ jV hS e s V).left
  have hca : c = a.left ≫ ιG hS e s V := rfl
  have hcb : c = b.left ≫ ιG hS e s V' := congrArg (fun k ↦ k.left) hab

  have hW : ∀ y₀ : Y.left, ∃ W : X.affineOpens, W ≤ V ∧ W ≤ V' ∧
      (pG hS e s).base (c.base y₀) ∈ W.1 := by
    intro y₀
    have h1 : (pG hS e s).base (c.base y₀) ∈ V.1 := by
      rw [hca]
      change ((a.left ≫ ιG hS e s V) ≫ pG hS e s).base y₀ ∈ V.1
      rw [Category.assoc, ιG_pG, ← Category.assoc, Scheme.Hom.comp_apply]
      exact ((a.left ≫ (PV hS e s V).p).base y₀).2
    have h2 : (pG hS e s).base (c.base y₀) ∈ V'.1 := by
      rw [hcb]
      change ((b.left ≫ ιG hS e s V') ≫ pG hS e s).base y₀ ∈ V'.1
      rw [Category.assoc, ιG_pG, ← Category.assoc, Scheme.Hom.comp_apply]
      exact ((b.left ≫ (PV hS e s V').p).base y₀).2
    obtain ⟨W, hW, hx, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show (pG hS e s).base (c.base y₀) ∈ V.1 ⊓ V'.1 from ⟨h1, h2⟩)
    exact ⟨⟨W, hW⟩, fun z hz ↦ (hle hz).1, fun z hz ↦ (hle hz).2, hx⟩
  choose W hWV hWV' hWx using hW
  let O : Y.left → Y.left.Opens := fun y₀ ↦ c ⁻¹ᵁ (ιG hS e s (W y₀)).opensRange
  have hO : ∀ y₀, y₀ ∈ O y₀ := fun y₀ ↦ mem_range_ιG hS e s (W y₀) _ (hWx y₀)
  refine eq_of_opens S.X₂ O (fun y₀ ↦ ⟨y₀, hO y₀⟩) fun y₀ ↦ ?_
  let Wy := W y₀
  have hr : Set.range ((O y₀).ι ≫ c).base ⊆ Set.range (ιG hS e s Wy).base := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  let c' := IsOpenImmersion.lift (ιG hS e s Wy) ((O y₀).ι ≫ c) hr
  have hc' : c' ≫ ιG hS e s Wy = (O y₀).ι ≫ c := IsOpenImmersion.lift_fac _ _ _
  let c'o : openObj (O y₀) ⟶ Eobj (UV Wy) (PV hS e s Wy) :=
    MorphismProperty.Over.homMk c' (by
      have h1 := MorphismProperty.Over.w (jV hS e s Wy)
      have h2 := MorphismProperty.Over.w (a ≫ jV hS e s V)
      change c' ≫ (Eobj (UV Wy) (PV hS e s Wy)).hom = (O y₀).ι ≫ Y.hom
      rw [← h1, ← Category.assoc]
      change (c' ≫ ιG hS e s Wy) ≫ _ = _
      rw [hc', Category.assoc]
      exact congrArg ((O y₀).ι ≫ ·) h2) trivial
  have ha : openHom (O y₀) ≫ a = c'o ≫ trE hS e s (hWV y₀) := by
    apply MorphismProperty.Over.Hom.ext
    rw [← cancel_mono (ιG hS e s V)]
    change (O y₀).ι ≫ a.left ≫ ιG hS e s V = c' ≫ (trE hS e s (hWV y₀)).left ≫ ιG hS e s V
    rw [trE_ιG, hc', ← hca]
  have hb : openHom (O y₀) ≫ b = c'o ≫ trE hS e s (hWV' y₀) := by
    apply MorphismProperty.Over.Hom.ext
    rw [← cancel_mono (ιG hS e s V')]
    change (O y₀).ι ≫ b.left ≫ ιG hS e s V' = c' ≫ (trE hS e s (hWV' y₀)).left ≫ ιG hS e s V'
    rw [trE_ιG, hc', ← hcb]
  rw [map_map_apply, map_map_apply, ha, hb]
  change (RV hS e s V).pt _ = (RV hS e s V').pt _
  rw [Real.pt_comp, Real.pt_comp, trE_pt, trE_pt]

end Pieces

end WeilConjectures.P1Proper.TorsorClass
end

end
