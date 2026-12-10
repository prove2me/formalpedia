-- Prove2me | solution 1 for QuantumImmunology.T31_mimicry_peak_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:33:36.652642+00:00
-- url     : https://prove2.me/submissions/db325a4d-a26e-4b4f-8a1d-b560e6a77df2

import Mathlib.Tactic

theorem solution (r S : Int) (hr : 0 < r) (hlt : r < S) :
    (S - r) * (S - r) + 4 * (r * S) - 2 * (r * (S + r)) = S * S - r * r ∧ 0 < S * S - r * r := by
  constructor
  · ring
  · nlinarith
