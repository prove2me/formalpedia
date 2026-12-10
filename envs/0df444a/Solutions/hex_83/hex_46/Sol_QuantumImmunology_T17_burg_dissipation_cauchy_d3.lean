-- Prove2me | solution 1 for QuantumImmunology.T17_burg_dissipation_cauchy_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:34:20.272251+00:00
-- url     : https://prove2.me/submissions/f848f836-5b64-4c28-9d78-8f5e9d4a93af

import Mathlib.Tactic

theorem solution (l1 l2 l3 : Int)
    (h1 : 0 < l1) (h2 : 0 < l2) (h3 : 0 < l3) :
    9 * (l1 * (l2 * l3)) ≤ (l1 + l2 + l3) * (l2 * l3 + l1 * l3 + l1 * l2) := by
  nlinarith [mul_nonneg h1.le (sq_nonneg (l2 - l3)), mul_nonneg h2.le (sq_nonneg (l1 - l3)), mul_nonneg h3.le (sq_nonneg (l1 - l2))]
