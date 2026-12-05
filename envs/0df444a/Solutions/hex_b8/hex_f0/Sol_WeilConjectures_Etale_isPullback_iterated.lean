-- Prove2me | solution 1 for WeilConjectures.Etale.isPullback_iterated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:01.201669+00:00
-- url     : https://prove2.me/submissions/7e36ebf2-047c-4f05-92ae-21f045c4e8b7

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isPullback_iterated`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- An iterated fibre product is a fibre product -/
theorem _root_.solution {W₀ W X T T' : Scheme.{0}} (f₁ : W₀ ⟶ W) (f₂ : W ⟶ X)
    (f₃ : X ⟶ T) (g : T' ⟶ T) :
    IsPullback (pullback.fst f₁ (pullback.fst f₂ (pullback.fst f₃ g)))
      (pullback.snd f₁ (pullback.fst f₂ (pullback.fst f₃ g)) ≫
        pullback.snd f₂ (pullback.fst f₃ g) ≫ pullback.snd f₃ g) (f₁ ≫ f₂ ≫ f₃) g := by
  have h23 := (IsPullback.of_hasPullback f₂ (pullback.fst f₃ g)).paste_vert
    (IsPullback.of_hasPullback f₃ g)
  exact (IsPullback.of_hasPullback f₁ (pullback.fst f₂ (pullback.fst f₃ g))).paste_vert h23
end

end
