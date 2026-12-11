-- Prove2me | solution 1 for QuantumMorphogenesis.T27_every_classical_activator_inhibitor_is_reactive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:20:06.590391+00:00
-- url     : https://prove2.me/submissions/43cba106-d982-4146-9899-73aed6befb5e

import Mathlib

theorem solution (g1 g2 a b : Int)
    (hg1 : g1 < 0) (hg2 : 0 < g2) :
    0 < (a + b) * (a + b) - 4 * (g1 * g2) := by
  nlinarith [mul_self_nonneg (a+b), mul_neg_of_neg_of_pos hg1 hg2]
