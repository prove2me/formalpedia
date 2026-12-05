-- Prove2me | solution 1 for WeilConjectures.Etale.isClosed_singleton_of_locallyQuasiFinite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:42.823901+00:00
-- url     : https://prove2.me/submissions/c28357b8-f6eb-4375-a2cc-fffc34906eb4

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isClosed_singleton_of_locallyQuasiFinite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- A point over a closed point along a locally quasi-finite morphism is closed -/
theorem _root_.solution {X Y : Scheme.{0}} (g : X ⟶ Y) [LocallyQuasiFinite g] (y : X)
    (hy : IsClosed ({g y} : Set Y)) : IsClosed ({y} : Set X) := by
  have hF : IsClosed (g.base ⁻¹' {g y}) := hy.preimage g.continuous
  have : DiscreteTopology ↥(g.base ⁻¹' {g y}) :=
    isDiscrete_iff_discreteTopology.mp (g.isDiscrete_preimage_singleton (g y))
  have h := hF.isClosedMap_subtype_val {(⟨y, rfl⟩ : ↥(g.base ⁻¹' {g y}))} (isClosed_discrete _)
  simpa using h

end WeilConjectures.Etale
end

end
