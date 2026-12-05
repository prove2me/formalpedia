-- Prove2me | solution 1 for WeilConjectures.Etale.higherShriekBaseChangeLevels_congr_u
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:22.296176+00:00
-- url     : https://prove2.me/submissions/d713367a-0439-42c4-844d-674fae10ba16

import Mathlib
import Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherShriekBaseChangeLevels_congr_u`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- The level base change map depends on the open square only up to equality -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j']
    {i : P' ⟶ P} {u₁ u₂ : U' ⟶ U} {v : Y' ⟶ Y} (hu : u₁ = u₂)
    (hJ₁ : IsPullback u₁ j' j i) (hJ₂ : IsPullback u₂ j' j i) (hP : IsPullback i p' p v) (q : ℕ) :
    higherShriekBaseChangeLevels ℓ j p j' p' hJ₁ hP q = higherShriekBaseChangeLevels ℓ j p j' p' hJ₂ hP q := by
  subst hu
  rfl

end WeilConjectures.Etale
end

end
