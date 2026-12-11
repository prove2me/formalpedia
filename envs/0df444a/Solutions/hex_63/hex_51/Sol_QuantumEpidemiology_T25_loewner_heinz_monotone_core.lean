-- Prove2me | solution 1 for QuantumEpidemiology.T25_loewner_heinz_monotone_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:26:44.895264+00:00
-- url     : https://prove2.me/submissions/9d56cd17-c029-4d23-bfad-11e2056b74d1

import Mathlib

theorem solution (k a1 a2 : Int)
    (_hk : 0 ≤ k) (ha1 : 0 ≤ a1) (hle : a1 ≤ a2) :
    k * k * (a1 * a1) ≤ k * k * (a2 * a2) := by
  have := mul_self_le_mul_self ha1 hle
  exact mul_le_mul_of_nonneg_left this (mul_self_nonneg k)
