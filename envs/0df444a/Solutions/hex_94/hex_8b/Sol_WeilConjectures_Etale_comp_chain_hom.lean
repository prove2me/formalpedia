-- Prove2me | solution 1 for WeilConjectures.Etale.comp_chain_hom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:50.630825+00:00
-- url     : https://prove2.me/submissions/5df773eb-a015-4325-8ef7-6284f072531e

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.comp_chain_hom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

variable {A : Type} [CommRing A]

/-- A composition identity in a category (second form) -/
theorem _root_.solution {C : Type*} [Category C] {L S' P Eo Uo : C} (ι : L ⟶ S') (ei : S' ⟶ P)
    (fst : P ⟶ Eo) (snd : P ⟶ L) (eh : Eo ⟶ Uo) (li : L ⟶ Uo) (sp : S' ⟶ L)
    (h1 : fst ≫ eh = snd ≫ li) (h2 : ei ≫ snd = sp) (h3 : ι ≫ sp = 𝟙 L) :
    (ι ≫ ei ≫ fst) ≫ eh = li := by
  simp only [Category.assoc]
  rw [h1, reassoc_of% h2, reassoc_of% h3]

end WeilConjectures.Etale
end

end
