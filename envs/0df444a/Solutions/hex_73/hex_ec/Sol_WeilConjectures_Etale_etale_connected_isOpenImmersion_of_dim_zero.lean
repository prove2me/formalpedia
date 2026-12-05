-- Prove2me | solution 1 for WeilConjectures.Etale.etale_connected_isOpenImmersion_of_dim_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:30.956157+00:00
-- url     : https://prove2.me/submissions/e00b84f5-997b-413b-9c15-e53c60943879

import Mathlib
import Theorems.hex_ab.hex_04.Thm_WeilConjectures_Etale_exists_openPoint_isIso_of_smoothOfRelativeDimension_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_connected_isOpenImmersion_of_dim_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- A connected étale scheme over a smooth scheme of dimension zero is an open point -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {U V : Scheme.{0}}
    (f : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 0 f] (a : V ⟶ U) [Etale a] [ConnectedSpace V] :
    IsOpenImmersion a ∧ IsIso (a ≫ f) := by
  have : Etale f := (Etale.iff_smoothOfRelativeDimension_zero (f := f)).mpr inferInstance

  have hsub : ∀ {W : Scheme.{0}} (g : W ⟶ Spec (.of K)), IsIso g → Subsingleton W := by
    intro W g hg
    refine ⟨fun x y => ?_⟩
    have hinj : Function.Injective g.base := (asIso g).hom.homeomorph.injective
    exact hinj (Subsingleton.elim _ _)

  have hopen : ∀ w : V, IsOpen ({w} : Set V) := by
    intro w
    obtain ⟨W, ι, hι, hw, hiso⟩ := exists_openPoint_isIso_of_smoothOfRelativeDimension_zero (a ≫ f) w
    have := hsub _ hiso
    have hr : Set.range ι.base = {w} := by
      obtain ⟨w₀, rfl⟩ := hw
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y₀, rfl⟩
        rw [Subsingleton.elim y₀ w₀]
      · rintro rfl
        exact ⟨w₀, rfl⟩
    rw [← hr]
    exact ι.isOpenEmbedding.isOpen_range
  have : DiscreteTopology V := discreteTopology_iff_isOpen_singleton.mpr hopen
  have : Subsingleton V := ⟨fun x y => isPreconnected_univ.subsingleton (Set.mem_univ x) (Set.mem_univ y)⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty V)

  have hV : IsIso (a ≫ f) := by
    obtain ⟨W, ι, hι, hw, hiso⟩ := exists_openPoint_isIso_of_smoothOfRelativeDimension_zero (a ≫ f) v
    have : IsIso ι := by
      rw [isIso_iff_isOpenImmersion_and_surjective]
      refine ⟨hι, ⟨fun y => ?_⟩⟩
      rw [Subsingleton.elim y v]
      exact hw
    have : a ≫ f = inv ι ≫ (ι ≫ a ≫ f) := by simp
    rw [this]
    infer_instance

  obtain ⟨W, ι, hι, hw, hiso⟩ := exists_openPoint_isIso_of_smoothOfRelativeDimension_zero f (a.base v)
  have hr : Set.range a.base ⊆ Set.range ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y v]
    exact hw
  have hfac : IsOpenImmersion.lift ι a hr ≫ ι = a := IsOpenImmersion.lift_fac ι a hr
  have : IsIso (IsOpenImmersion.lift ι a hr ≫ ι ≫ f) := by
    rw [← Category.assoc, hfac]
    exact hV
  have : IsIso (IsOpenImmersion.lift ι a hr) := IsIso.of_isIso_comp_right _ (ι ≫ f)
  refine ⟨?_, hV⟩
  rw [← hfac]
  infer_instance

end WeilConjectures.Etale
end

end
