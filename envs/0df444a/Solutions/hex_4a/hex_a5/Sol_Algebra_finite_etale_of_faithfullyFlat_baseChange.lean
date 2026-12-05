-- Prove2me | solution 1 for Algebra.finite_etale_of_faithfullyFlat_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:06.353726+00:00
-- url     : https://prove2.me/submissions/79eb9a55-1a4a-49e2-8a09-4ee0d883de9f

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.finite_etale_of_faithfullyFlat_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u v w

open TensorProduct

/-- Finite étaleness descends along faithfully flat maps -/
theorem _root_.solution
    (R : Type u) (B : Type v) (S : Type w)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.Finite S (S ⊗[R] B)]
    [Algebra.Etale S (S ⊗[R] B)] :
    Module.Finite R B ∧ Algebra.Etale R B := by
  exact ⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (R := R) (M := B) S,
    Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat (R := R) (S := B) S⟩

end
