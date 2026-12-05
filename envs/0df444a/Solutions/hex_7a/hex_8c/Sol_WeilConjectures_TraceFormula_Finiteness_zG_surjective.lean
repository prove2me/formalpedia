-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.zG_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:30.025953+00:00
-- url     : https://prove2.me/submissions/3f176c48-40f9-4a2a-9869-8da800974cf5

import Mathlib
import Theorems.hex_a1.hex_4e.Thm_WeilConjectures_TraceFormula_Finiteness_zG_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.zG_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : LocFramed L M₀)

/-- Every frame is a restriction of the glued frame -/
theorem _root_.solution {W : X.Etale} (f : M₀ →+ Γs L W) (hf : IsFrame f) :
    ∃ t : W ⟶ PG hL, frRes (zG hL) t = f := by
  let O : X.affineOpens → W.left.Opens := fun V ↦ W.hom ⁻¹ᵁ V.1
  have hO : TopologicalSpace.IsOpenCover O := by
    apply TopologicalSpace.IsOpenCover.mk
    ext w
    simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    obtain ⟨V, hV⟩ := exists_affine_mem (W.hom w)
    exact ⟨V, hV⟩
  let wV : ∀ V, openObj (O V) ⟶ UV V := fun V ↦ MorphismProperty.Over.homMk
    (IsOpenImmersion.lift V.1.ι ((O V).ι ≫ W.hom) (by
      rintro _ ⟨y, rfl⟩
      exact (mem_range_ι' V.1 _).2 y.2)) (by
      change _ ≫ V.1.ι ≫ 𝟙 X = (O V).ι ≫ W.hom
      rw [Category.comp_id, IsOpenImmersion.lift_fac]) trivial
  have ht : ∀ V, ∃ t : openObj (O V) ⟶ (RV hL V).P, t ≫ (RV hL V).π = wV V ∧
      frRes (RV hL V).z t = frRes f (openHom (O V)) := fun V ↦
    (RV hL V).surj _ _ (hf.restrict _)
  choose t htπ htz using ht
  have hframe : ∀ V, frRes (zG hL) (t V ≫ jV hL V) = frRes f (openHom (O V)) := fun V ↦ by
    rw [← frRes_frRes, zG_jV, htz]
  let 𝒰 := W.left.openCoverOfIsOpenCover O hO
  let σ := 𝒰.glueMorphisms (fun V ↦ (t V ≫ jV hL V).left) (fun (V V' : X.affineOpens) ↦ by
    let Qo : X.Etale := Scheme.Etale.mk (pullback.fst (O V).ι (O V').ι ≫ (O V).ι ≫ W.hom)
    let fO : Qo ⟶ openObj (O V) := MorphismProperty.Over.homMk (pullback.fst _ _) rfl trivial
    let sO : Qo ⟶ openObj (O V') := MorphismProperty.Over.homMk (pullback.snd _ _) (by
      exact (pullback.condition_assoc (f := (O V).ι) (g := (O V').ι) W.hom).symm) trivial
    have hfs : fO ≫ openHom (O V) = sO ≫ openHom (O V') :=
      MorphismProperty.Over.Hom.ext pullback.condition
    have := zG_injective hL (fO ≫ t V ≫ jV hL V) (sO ≫ t V' ≫ jV hL V') (by
      rw [← frRes_frRes (zG hL) (t V ≫ jV hL V) fO, ← frRes_frRes (zG hL) (t V' ≫ jV hL V') sO,
        hframe, hframe, frRes_frRes, frRes_frRes, hfs])
    exact congrArg (fun k ↦ k.left) this)
  have hσ : ∀ V, (O V).ι ≫ σ = (t V ≫ jV hL V).left := fun V ↦
    Scheme.Cover.ι_glueMorphisms 𝒰 _ _ V
  have hσw : σ ≫ pG hL = W.hom := by
    refine Scheme.Cover.hom_ext 𝒰 _ _ fun V ↦ ?_
    change (O V).ι ≫ _ = (O V).ι ≫ _
    rw [← Category.assoc, hσ]
    exact MorphismProperty.Over.w (t V ≫ jV hL V)
  let tt : W ⟶ PG hL := MorphismProperty.Over.homMk σ hσw trivial
  refine ⟨tt, ?_⟩
  have hO' : ∀ w : W.left, ∃ V, w ∈ Set.range (openHom (O V)).left := fun w ↦ by
    obtain ⟨V, hV⟩ := exists_affine_mem (W.hom w)
    exact ⟨V, (mem_range_ι' (O V) w).2 hV⟩
  ext m
  refine eq_of_fam L (fun V ↦ openHom (O V)) hO' fun V ↦ ?_
  have hk : openHom (O V) ≫ tt = t V ≫ jV hL V := MorphismProperty.Over.Hom.ext (hσ V)
  rw [frRes_apply, map_map, ← frRes_apply, hk, hframe, frRes_apply]

end WeilConjectures.TraceFormula.Finiteness
end

end
