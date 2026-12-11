-- Prove2me | solution 1 for QuantumEpigenetics.T20_transverse_decay_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:02:34.949873+00:00
-- url     : https://prove2.me/submissions/2c6908f0-1f71-4d03-9a62-fda31b19e648

import Mathlib.Tactic

theorem solution (g x z : Int) (hg : 0 ≤ g) : -(2 * g * (x * x) * (z * z)) ≤ 0 := by
  have := mul_nonneg hg (mul_nonneg (mul_self_nonneg x) (mul_self_nonneg z))
  nlinarith [this]
