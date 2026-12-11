-- Prove2me | solution 1 for QuantumMorphogenesis.T14_radical_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:20:22.919411+00:00
-- url     : https://prove2.me/submissions/6415084f-a24e-44be-8366-d16e585c9ace

import Mathlib

theorem solution (a b u : Int) :
    4 * ((a + u) * (b - u)) ≤ (a + b) * (a + b) := by
  nlinarith [sq_nonneg (a + u - (b - u))]
