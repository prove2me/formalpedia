-- Prove2me | solution 1 for WeilConjectures.Etale.etale_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:01.301087+00:00
-- url     : https://prove2.me/submissions/e8d2ac95-22dc-4c99-a395-516bf753cd4d

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_of_isPushout`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Étaleness is stable under base change -/
theorem _root_.solution {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']
    [Algebra.Etale R R'] : Algebra.Etale S S' := by
  exact Algebra.Etale.of_equiv (Algebra.IsPushout.equiv R S R' S')

end WeilConjectures.Etale

end
