-- Prove2me | solution 1 for PrimeSpectrum.exists_range_comap_eq_compl_of_isConstructible
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:09.305467+00:00
-- url     : https://prove2.me/submissions/d84b12aa-8f40-4b36-88f3-921e132f7660

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `PrimeSpectrum.exists_range_comap_eq_compl_of_isConstructible`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

/-- The complement of a constructible subset of Spec A is the image of an affine scheme -/
theorem _root_.solution
    {R : Type u} [CommRing R] {s : Set (PrimeSpectrum R)}
    (hs : Topology.IsConstructible s) :
    ∃ (S : Type u) (_ : CommRing S) (f : R →+* S),
      Set.range (PrimeSpectrum.comap f) = sᶜ := by
  exact PrimeSpectrum.exists_range_eq_of_isConstructible
    (Topology.isConstructible_compl.mpr hs)

end
