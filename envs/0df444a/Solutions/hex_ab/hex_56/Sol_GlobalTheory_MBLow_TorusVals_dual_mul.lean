-- Prove2me | solution 1 for GlobalTheory.MBLow.TorusVals.dual_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:10:37.902124+00:00
-- url     : https://prove2.me/submissions/1ca56f18-b882-412a-9e3a-b4c73efd7137

import Mathlib
theorem solution {R : Type} [CommRing R] (a b : R) : ((1 : DualNumber R) + TrivSqZeroExt.inr a) * (1 + TrivSqZeroExt.inr b) = 1 + TrivSqZeroExt.inr (a + b) := by
  ext <;> simp [add_mul, mul_add]
