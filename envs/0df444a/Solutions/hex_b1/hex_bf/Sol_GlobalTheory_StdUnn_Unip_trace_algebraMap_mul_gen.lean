-- Prove2me | solution 1 for GlobalTheory.StdUnn.Unip.trace_algebraMap_mul_gen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:25:17.394617+00:00
-- url     : https://prove2.me/submissions/9530bc14-3f3e-4737-9520-5d2736e4bef2

import Mathlib
set_option autoImplicit false

theorem solution {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (a : R) (t : S) :
    Algebra.trace R S (algebraMap R S a * t) = a * Algebra.trace R S t := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
