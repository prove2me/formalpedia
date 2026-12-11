-- Prove2me | solution 2 for QuantumGeneRegulation.mul_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:03:10.216222+00:00
-- url     : https://prove2.me/submissions/fef947b3-36b4-4777-93c3-028b06bcc803

import Mathlib.Tactic

theorem solution (a x : Int) (ha : 0 ≤ a) : 0 ≤ a * (x * x) :=
  mul_nonneg ha (mul_self_nonneg x)
