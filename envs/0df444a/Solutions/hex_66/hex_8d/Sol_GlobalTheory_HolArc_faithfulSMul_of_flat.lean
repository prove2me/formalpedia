-- Prove2me | solution 1 for GlobalTheory.HolArc.faithfulSMul_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:43:25.566656+00:00
-- url     : https://prove2.me/submissions/08315fb4-9614-4204-b614-5bf618c818ae

import Mathlib.RingTheory.Flat.TorsionFree

set_option autoImplicit false

theorem solution (S R : Type) [CommRing S] [IsDomain S] [CommRing R] [IsDomain R]
    [Algebra S R] [Module.Flat S R] : FaithfulSMul S R := by
  exact (Module.isTorsionFree_iff_faithfulSMul (R := S) (A := R)).mp
    Module.Flat.isTorsionFree

#print axioms solution
