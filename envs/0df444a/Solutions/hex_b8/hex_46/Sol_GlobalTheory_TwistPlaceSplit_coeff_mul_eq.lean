-- Prove2me | solution 1 for GlobalTheory.TwistPlaceSplit.coeff_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:50:45.228675+00:00
-- url     : https://prove2.me/submissions/eeaea311-04ff-4a51-85a6-17c984089d8e

import Mathlib

theorem solution {G : Type} [AddMonoid G] (x y : AddMonoidAlgebra ℂ G) :
    (x * y).coeff = x.coeff.sum fun g a => y.coeff.sum fun h b => Finsupp.single (g + h) (a * b) := by
  simp [AddMonoidAlgebra.mul_def]
