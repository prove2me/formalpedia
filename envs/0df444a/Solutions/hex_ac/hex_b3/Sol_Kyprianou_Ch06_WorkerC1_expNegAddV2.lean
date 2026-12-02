-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.expNegAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:11:35.804915+00:00
-- url     : https://prove2.me/submissions/c0545e35-9c03-4584-84d7-995e244dbe0b

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
  rw [neg_add, Real.exp_add]
