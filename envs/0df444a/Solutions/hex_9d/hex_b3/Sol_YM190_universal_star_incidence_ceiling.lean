-- Prove2me | solution 1 for YM190.universal_star_incidence_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:53:48.782206+00:00
-- url     : https://prove2.me/submissions/f88a0a9e-0264-4fc7-ac4c-2e4515695f0e

import Mathlib

theorem solution (k h : Nat) (hk : 1 ≤ k) :
    k * (16 - 2 * k - h) ≤ 7 * (2 * k + h) := by
  have h1 : 16 - 2 * k - h ≤ 14 := by omega
  by_cases hk8 : k ≤ 7
  · interval_cases k <;> omega
  · have : 16 - 2 * k - h = 0 := by omega
    simp [this]
