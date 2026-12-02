-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.expMulSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:52:42.020932+00:00
-- url     : https://prove2.me/submissions/922dad0f-d028-42aa-923f-37c316e660c1

import Mathlib
set_option autoImplicit false
theorem solution
    (t : Real) : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by
  have h : (-t) + (-t) = -(2 * t) := by ring
  rw [← h, Real.exp_add]
