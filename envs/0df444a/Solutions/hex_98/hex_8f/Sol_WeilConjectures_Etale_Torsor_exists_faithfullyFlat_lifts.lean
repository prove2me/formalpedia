-- Prove2me | solution 1 for WeilConjectures.Etale.Torsor.exists_faithfullyFlat_lifts
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:49.793812+00:00
-- url     : https://prove2.me/submissions/fbbe256a-d729-483c-aa8d-c0a1c996d633

import Mathlib
import Definitions.hex_dc.hex_4b.Def_WeilConjectures_Etale_TorsorCover
import Theorems.hex_86.hex_a6.Thm_WeilConjectures_Etale_exists_glue_ofArrows

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Torsor.exists_faithfullyFlat_lifts`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)

section Pi

variable {σ : Type u} [Fintype σ] [DecidableEq σ] (A : σ → Type u) [∀ i, CommRing (A i)]
  [∀ i, Algebra R (A i)] [∀ i, Algebra.Etale R (A i)]

end Pi

variable {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]

/-- A torsor class lifts after a faithfully flat étale extension -/
theorem _root_.solution
    (s : ToType ((Sq (X := Z) (coef ι)).X₃.obj.obj (op (topEtale Z)))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S)
      (x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))), Lifts s x := by
  classical
  have : CompactSpace (topEtale Z).left :=
    @Homeomorph.compactSpace _ _ _ _ (inferInstanceAs (CompactSpace (PrimeSpectrum R)))
      θ.inv.homeomorph
  have hR := imageSieve_mem _ (Sq_shortExact (X := Z) (coef ι)) s
  obtain ⟨σ, hσ, W, f, hW, hfS, hsurj⟩ := FilteredColim.exists_affine_refinement hR
  have : Fintype σ := Fintype.ofFinite σ
  let A : σ → Type u := fun α ↦ Γa θ (W α)
  let S := ∀ α, A α
  choose t ht using hfS
  let xα : ∀ α, ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ (A α)))) :=
    fun α ↦ (Sq (coef ι)).X₂.obj.map (toW θ (W α)).op (t α)
  obtain ⟨x, hx⟩ := exists_glue_ofArrows (Sq (X := Z) (coef ι)).X₂ (evalHom θ A)
    (iUnion_range_evalHom θ A) (disjoint_range_evalHom θ A) (mono_evalHom_left θ A) xα
  have hlifts : Lifts s x := by
    apply isSeparated_ofArrows (Sq (X := Z) (coef ι)).X₃ (evalHom θ A)
      (iUnion_range_evalHom θ A)
    intro α
    rw [← NatTrans.naturality_apply, hx α]
    simp only [xα]
    rw [NatTrans.naturality_apply, ht α, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      toTop_unique (toW θ (W α) ≫ f α) (toTop _), toTop_unique (evalHom θ A α ≫ toTop _) (toTop _)]
  refine ⟨S, inferInstance, inferInstance, inferInstance, ?_, x, hlifts⟩
  refine Module.FaithfullyFlat.of_comap_surjective fun p ↦ ?_
  obtain ⟨α, w, hw⟩ := hsurj (θ.inv p)
  obtain ⟨P', hP'⟩ := exists_toW_eq θ (W α) w
  refine ⟨(evalHom θ A α).left P', ?_⟩
  have e1 : (evalHom θ A α).left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (A α))) := by
    rw [left_comp_specMap]
    simp
  have e2 : (toW θ (W α)).left ≫ (W α).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (A α))) ≫ θ.inv :=
    MorphismProperty.Over.w _
  have e3 : (f α).left ≫ 𝟙 _ = (W α).hom := MorphismProperty.Over.w (f α)
  have : (Spec.map (CommRingCat.ofHom (algebraMap R S))) ((evalHom θ A α).left P') = p := by
    calc (Spec.map (CommRingCat.ofHom (algebraMap R S))) ((evalHom θ A α).left P')
        = ((evalHom θ A α).left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) P' := rfl
      _ = ((Spec.map (CommRingCat.ofHom (algebraMap R (A α))) ≫ θ.inv) ≫ θ.hom) P' := by
          rw [e1, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
      _ = θ.hom (((toW θ (W α)).left ≫ (W α).hom) P') := by rw [e2]; rfl
      _ = θ.hom ((W α).hom w) := by rw [← hP']; rfl
      _ = θ.hom (((f α).left ≫ 𝟙 _) w) := by rw [e3]; rfl
      _ = θ.hom (θ.inv p) := by rw [← hw]; rfl
      _ = p := by
          change (θ.inv ≫ θ.hom) p = p
          rw [Iso.inv_hom_id]
          rfl
  rw [Spec.map_base] at this
  exact this

end WeilConjectures.Etale.Torsor
end

end
