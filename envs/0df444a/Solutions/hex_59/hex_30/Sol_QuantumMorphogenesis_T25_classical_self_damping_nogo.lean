-- Prove2me | solution 1 for QuantumMorphogenesis.T25_classical_self_damping_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:20:55.676269+00:00
-- url     : https://prove2.me/submissions/4729695a-8a05-43d1-9b79-1b2307da4674

import Mathlib

theorem solution (g1 g2 a b D1 D2 k2 : Int)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hdet : 0 < g1 * g2 - a * b)
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hk : 0 ≤ k2) :
    0 < (g1 * g2 - a * b) + (D1 * g2 + D2 * g1) * k2 + (D1 * D2) * (k2 * k2) := by
  have h1 : 0 ≤ (D1 * g2 + D2 * g1) * k2 := mul_nonneg (by positivity) hk
  have h2 : 0 ≤ (D1 * D2) * (k2 * k2) := mul_nonneg (by positivity) (mul_self_nonneg k2)
  linarith
