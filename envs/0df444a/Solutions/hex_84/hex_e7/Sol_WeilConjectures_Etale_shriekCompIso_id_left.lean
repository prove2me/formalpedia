-- Prove2me | solution 1 for WeilConjectures.Etale.shriekCompIso_id_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:19.018404+00:00
-- url     : https://prove2.me/submissions/3f3909e0-127d-4342-a4bb-83ed2739e9cd

import Mathlib
import Theorems.hex_ec.hex_28.Thm_WeilConjectures_Etale_conjugateEquiv_shriekCompIso_hom
import Theorems.hex_f9.hex_e2.Thm_WeilConjectures_Etale_conjugateEquiv_shriekIdIso_hom
import Theorems.hex_35.hex_d3.Thm_WeilConjectures_Etale_restrCompIso_id_left

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekCompIso_id_left`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

private theorem conjugateEquiv_shriek_eqToHom {A B : Scheme.{0}} {e e' : A ⟶ B} [Etale e] [Etale e']
    (h : e = e') (hs : shriek e = shriek e') (hr : restr e' = restr e) :
    conjugateEquiv (shriekAdj e') (shriekAdj e) (eqToHom hs) = eqToHom hr := by
  subst h
  simp [conjugateEquiv_id]

/-- Unit axiom for the composition of extensions by zero -/
theorem _root_.solution {X T : Scheme.{0}} (u : X ⟶ T) [Etale u] :
    (shriekCompIso (𝟙 X) u).hom ≫ Functor.whiskerRight (shriekIdIso X).hom (shriek u) ≫
        (Functor.leftUnitor (shriek u)).hom =
      eqToHom (by simp only [Category.id_comp]) := by
  apply (conjugateEquiv (shriekAdj u) (shriekAdj (𝟙 X ≫ u))).injective
  rw [← conjugateEquiv_comp (shriekAdj u) ((shriekAdj (𝟙 X)).comp (shriekAdj u))
      (shriekAdj (𝟙 X ≫ u)),
    ← conjugateEquiv_comp (shriekAdj u) (Adjunction.id.comp (shriekAdj u))
      ((shriekAdj (𝟙 X)).comp (shriekAdj u)),
    conjugateEquiv_leftUnitor_hom, conjugateEquiv_whiskerRight, conjugateEquiv_shriekIdIso_hom,
    conjugateEquiv_shriekCompIso_hom,
    conjugateEquiv_shriek_eqToHom (Category.id_comp u) _ (by simp only [Category.id_comp])]
  have d0 := restrCompIso_id_left u
  have hinv : (restrCompIso (𝟙 X) u).inv =
      Functor.whiskerLeft (restr u) (restrIdIso X).hom ≫ (Functor.rightUnitor (restr u)).hom ≫
        eqToHom (by simp only [Category.id_comp]) := by
    rw [← cancel_epi (restrCompIso (𝟙 X) u).hom, Iso.hom_inv_id, ← Category.assoc,
      ← Category.assoc, Category.assoc _ _ (Functor.rightUnitor (restr u)).hom, d0, eqToHom_trans,
      eqToHom_refl]
  rw [hinv]
  ext F
  simp

end WeilConjectures.Etale
end

end
