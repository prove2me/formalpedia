-- Prove2me | solution 1 for GlobalTheory.HeckeLevel.add_mul_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:36:54.56847+00:00
-- url     : https://prove2.me/submissions/6bc85414-1cf3-4a8d-8d24-f3d31f23dc7a

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {R : Type} [CommRing R] (m c : ℕ) (w : R) :
    1 + ((m * c : ℕ) : R) * w - 1 = m • ((c : R) * w) := by
  rw [add_sub_cancel_left]; simp [nsmul_eq_mul, mul_assoc]
