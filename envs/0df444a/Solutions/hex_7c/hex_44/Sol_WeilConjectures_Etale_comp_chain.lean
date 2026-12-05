-- Prove2me | solution 1 for WeilConjectures.Etale.comp_chain
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:20:49.737597+00:00
-- url     : https://prove2.me/submissions/a159909e-f4f0-4d5b-9237-f095388b3d1b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.comp_chain`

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

/-- A composition identity in a category (first form) -/
theorem _root_.solution {C : Type*} [Category C] {Lm Ln Sm Sn P Q R B E : C}
    (ι : Lm ⟶ Sm) (s : Sm ⟶ P) (b : P ⟶ Q) (c : Q ⟶ R) (fm : R ⟶ E) (fbc : Q ⟶ B)
    (fn : B ⟶ E) (fs : P ⟶ Sn) (ei : Sn ⟶ B) (split : Sm ⟶ Sn) (t : Lm ⟶ Ln) (ι' : Ln ⟶ Sn)
    (h4 : c ≫ fm = fbc ≫ fn) (h3 : b ≫ fbc = fs ≫ ei) (h1 : s ≫ fs = split)
    (h2 : ι ≫ split = t ≫ ι') :
    ι ≫ (s ≫ b ≫ c) ≫ fm = t ≫ ι' ≫ ei ≫ fn := by
  simp only [Category.assoc]
  rw [h4, reassoc_of% h3, reassoc_of% h1, reassoc_of% h2]

end WeilConjectures.Etale
end

end
