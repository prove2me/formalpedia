-- Prove2me | solution 1 for WeilConjectures.Etale.pullbackComp_inv_left_fst
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:28:17.480792+00:00
-- url     : https://prove2.me/submissions/bebd4888-bcba-40ae-8eb2-5a37c740244b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullbackComp_inv_left_fst`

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

/-- Iterated pullback of étale objects and first projections -/
theorem _root_.solution {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (hfg : fg = f ≫ g) (B : Z.Etale) :
    ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g (fg := fg)
      (hfg := hfg)).app B).inv.left ≫ pullback.fst B.hom fg =
        pullback.fst (pullback.snd B.hom g) f ≫ pullback.fst B.hom g := by
  subst hfg
  simp
  exact pullbackLeftPullbackSndIso_hom_fst _ _ _

end WeilConjectures.Etale
end

end
