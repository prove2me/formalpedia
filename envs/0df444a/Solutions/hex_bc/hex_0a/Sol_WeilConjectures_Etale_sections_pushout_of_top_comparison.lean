-- Prove2me | solution 1 for WeilConjectures.Etale.sections_pushout_of_top_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:37.778074+00:00
-- url     : https://prove2.me/submissions/dc327a60-f7f9-4002-bf63-b758450d6059

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sections_pushout_of_top_comparison`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped TensorProduct

namespace WeilConjectures.Etale

private lemma sections_pushout_of_comparison
    {R : Type u} [ringR : CommRing R] {X W : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (g : W ⟶ Spec (.of R))
    [comparisonIso : IsIso (sectionBaseChange f g)] :
    IsPushout (CommRingCat.ofHom (sectionRingMap f))
      (CommRingCat.ofHom (sectionRingMap g))
      (pullback.fst f g).appTop (pullback.snd f g).appTop := by
  refine (IsPushout.of_hasPushout
    (CommRingCat.ofHom (sectionRingMap f)) (CommRingCat.ofHom (sectionRingMap g))).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (sectionBaseChange f g))
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) ?_ ?_
  · simp only [asIso_hom, Iso.refl_hom, Category.id_comp,
      sectionBaseChange, pushout.inl_desc]
  · simp only [asIso_hom, Iso.refl_hom, Category.id_comp,
      sectionBaseChange, pushout.inr_desc]

/-- Section rings form a pushout when the comparison map is an isomorphism -/
theorem _root_.solution
    {R S : Type u} [ringR : CommRing R] [ringS : CommRing S]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Spec (.of S) ⟶ Spec (.of R))
    [comparisonIso : IsIso (sectionBaseChange f ((Spec (.of S)).topIso.hom ≫ g))] :
    IsPushout (CommRingCat.ofHom (sectionRingMap f))
      (CommRingCat.ofHom (sectionRingMap g))
      (pullback.fst f g).appTop (pullback.snd f g).appTop := by
  let h := (Spec (.of S)).topIso
  let g₀ := h.hom ≫ g
  let j : pullback f g₀ ⟶ pullback f g :=
    pullback.map f g₀ f g (𝟙 X) h.hom (𝟙 _) (by simp) (by simp [g₀])
  let pullbackMapIso : IsIso j := by dsimp [j]; infer_instance
  let topSectionsIso : IsIso h.hom.appTop := by
    show IsIso (h.hom.app ⊤)
    infer_instance
  let changedSectionsIso : IsIso j.appTop := by
    show IsIso (j.app ⊤)
    infer_instance
  have hfst : (pullback.fst f g).appTop ≫ j.appTop = (pullback.fst f g₀).appTop := by
    have H : j ≫ pullback.fst f g = pullback.fst f g₀ := by
      simp only [j, pullback.map, pullback.lift_fst, Category.comp_id]
    simpa only [Scheme.Hom.comp_appTop] using congrArg (fun a => a.appTop) H
  have hsnd : (pullback.snd f g).appTop ≫ j.appTop =
      h.hom.appTop ≫ (pullback.snd f g₀).appTop := by
    have H : j ≫ pullback.snd f g = pullback.snd f g₀ ≫ h.hom := by
      simp only [j, pullback.map, pullback.lift_snd]
    simpa only [Scheme.Hom.comp_appTop] using congrArg (fun a => a.appTop) H
  have H₀ := sections_pushout_of_comparison f g₀
  refine H₀.of_iso (Iso.refl _) (Iso.refl _) (asIso h.hom.appTop).symm
    (asIso j.appTop).symm ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · change CommRingCat.ofHom (sectionRingMap g₀) ≫ inv h.hom.appTop =
      (𝟙 _) ≫ CommRingCat.ofHom (sectionRingMap g)
    simp only [sectionRingMap, CommRingCat.ofHom_hom, g₀, Scheme.Hom.comp_appTop,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply (cancel_mono j.appTop).mp
    simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hfst.symm
  · apply (cancel_mono j.appTop).mp
    simp only [Iso.symm_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
    rw [hsnd, IsIso.inv_hom_id_assoc]

end WeilConjectures.Etale
end

end
