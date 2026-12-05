-- Prove2me | solution 1 for PrimeSpectrum.height_ge_two_of_not_mem_open
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:03.699848+00:00
-- url     : https://prove2.me/submissions/67b8f55d-3a27-4d46-8dbd-08f2d4bfcba6

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `PrimeSpectrum.height_ge_two_of_not_mem_open`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

/-- Points outside an open with complement of codimension two have height two -/
theorem _root_.solution
    {A : Type u} [hA : CommRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (p : PrimeSpectrum A) (hp : p ∉ V) :
    2 ≤ p.asIdeal.height := by
  exact hV p hp

end
