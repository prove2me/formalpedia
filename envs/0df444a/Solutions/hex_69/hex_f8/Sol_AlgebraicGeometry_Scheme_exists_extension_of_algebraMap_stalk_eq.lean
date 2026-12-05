-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.exists_extension_of_algebraMap_stalk_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:23.66234+00:00
-- url     : https://prove2.me/submissions/63bfc898-57fb-4f04-aee9-a243e3d922f5

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.exists_extension_of_algebraMap_stalk_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open AlgebraicGeometry TopologicalSpace Order CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

/-- A section regular at a set of points extends to an open containing them -/
theorem _root_.solution
    (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U] (f : Γ(X, U)) (S : Set X)
    (hS : ∀ x ∈ S, ∃ g : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField g = X.germToFunctionField U f) :
    ∃ (W : X.Opens) (hUW : U ≤ W) (s : Γ(X, W)),
      (∀ x ∈ S, x ∈ W) ∧ X.presheaf.map (homOfLE hUW).op s = f := by
  classical
  choose g hg using hS
  have hrep : ∀ (x : X) (hx : x ∈ S), ∃ (V : X.Opens) (hxV : x ∈ V) (s : Γ(X, V)),
      X.presheaf.germ V x hxV s = g x hx :=
    fun x hx => TopCat.Presheaf.exists_germ_eq X.presheaf (g x hx)
  choose V hxV s hs using hrep
  let Vf : Option S → X.Opens := fun i => Option.elim i U (fun x => V x.1 x.2)
  let sf : ∀ i : Option S, Γ(X, Vf i) := fun i =>
    Option.rec (motive := fun i => Γ(X, Vf i)) f (fun x => s x.1 x.2) i

  have key : ∀ (i : Option S) (y : X) (hy : y ∈ Vf i),
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ (Vf i) y hy (sf i)) =
        X.germToFunctionField U f := by
    rintro (_ | ⟨x, hx⟩) y hy
    · change algebraMap _ _ (X.presheaf.germ U y hy f) = _
      exact Scheme.algebraMap_germ_eq_germToFunctionField X (show y ∈ U from hy) f
    · change algebraMap _ _ (X.presheaf.germ (V x hx) y hy (s x hx)) = _
      have : Nonempty (V x hx) := ⟨⟨x, hxV x hx⟩⟩
      rw [Scheme.algebraMap_germ_eq_germToFunctionField X (show y ∈ V x hx from hy),
        ← Scheme.algebraMap_germ_eq_germToFunctionField X (hxV x hx), hs x hx, hg x hx]

  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.1 Vf sf := by
    intro i j
    apply TopCat.Presheaf.section_ext X.sheaf
    intro y hy
    change X.presheaf.germ _ y hy (X.presheaf.map _ (sf i)) =
      X.presheaf.germ _ y hy (X.presheaf.map _ (sf j))
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    apply IsFractionRing.injective (X.presheaf.stalk y) X.functionField
    rw [key i y, key j y]
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing X.sheaf Vf sf hcompat
  have hUW : U ≤ iSup Vf := le_iSup Vf none
  refine ⟨iSup Vf, hUW, t, fun x hx => ?_, ?_⟩
  · exact (TopologicalSpace.Opens.mem_iSup).mpr ⟨some ⟨x, hx⟩, hxV x hx⟩
  · have h := ht none
    rwa [show (homOfLE hUW) = TopologicalSpace.Opens.leSupr Vf none from Subsingleton.elim _ _]

end AlgebraicGeometry.Scheme
end

end
