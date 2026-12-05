-- Prove2me | solution 1 for WeilConjectures.Homological.eq_of_map_eq_of_isIso_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:12.923734+00:00
-- url     : https://prove2.me/submissions/e4347163-c533-4f13-afd7-91aae7265407

import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.eq_of_map_eq_of_isIso_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory

namespace WeilConjectures.Homological

/-- A left adjoint with invertible unit is faithful on isomorphic images -/
theorem _root_.solution {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [IsIso adj.unit] {A B : C} {M N : D} (eM : M ≅ L.obj A) (eN : N ≅ L.obj B)
    {f g : M ⟶ N} (h : R.map f = R.map g) : f = g := by
  let hF := adj.fullyFaithfulLOfIsIsoUnit
  have key : eM.inv ≫ f ≫ eN.hom = eM.inv ≫ g ≫ eN.hom := by
    rw [← hF.map_preimage (eM.inv ≫ f ≫ eN.hom), ← hF.map_preimage (eM.inv ≫ g ≫ eN.hom)]
    congr 1
    change adj.homEquiv _ _ (eM.inv ≫ f ≫ eN.hom) ≫ _ = adj.homEquiv _ _ (eM.inv ≫ g ≫ eN.hom) ≫ _
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, h]
  simpa using key
end Homological
end WeilConjectures

end
