-- Prove2me | solution 1 for WeilConjectures.Etale.comp_chain_structure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:51.708434+00:00
-- url     : https://prove2.me/submissions/f9a20b4e-4ce1-4c93-b4e1-f6057000a272

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.comp_chain_structure`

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

/-- A composition identity in a category (third form) -/
theorem _root_.solution {C : Type*} [Category C] {L S' P Eo Uo X Q : C}
    (ι : L ⟶ S') (ei : S' ⟶ P) (fst : P ⟶ Eo) (snd : P ⟶ L) (eh : Eo ⟶ Uo) (li : L ⟶ Uo)
    (ui : Uo ⟶ X) (sp : S' ⟶ L) (lqp : L ⟶ Q) (qi : Q ⟶ X)
    (ha : fst ≫ eh = snd ≫ li) (hb : ei ≫ snd = sp) (hc : ι ≫ sp = 𝟙 L)
    (hd : li ≫ ui = lqp ≫ qi) : (ι ≫ ei ≫ fst) ≫ eh ≫ ui = lqp ≫ qi := by
  simp only [Category.assoc]
  rw [reassoc_of% ha, reassoc_of% hb, reassoc_of% hc, hd]

end WeilConjectures.Etale
end

end
