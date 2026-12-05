-- Prove2me | solution 1 for WeilConjectures.Etale.higherShriekBaseChangeLevels_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:21.35765+00:00
-- url     : https://prove2.me/submissions/2fea6b76-8035-409d-8f00-497ce64e242c

import Mathlib
import Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherShriekBaseChangeLevels_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.CurveTr (Dsh)
namespace WeilConjectures.Etale
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

/-- Components of the base change map on levels -/
theorem _root_.solution (q ν : ℕ) :
    (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP q).app ν =
      (higherShriekBaseChange j p j' p' hJ hP q).app ((Dsh ℓ U).obj ν) ≫
        (RfShriek.higher j' p' q).map (constIso u _).hom := by
  simp only [higherShriekBaseChangeLevels, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, constIso]
  rfl

end WeilConjectures.Etale
end

end
