-- Prove2me | solution 1 for QuantumIonChannels.T21_E_zero_absolute_leak_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:18:29.800995+00:00
-- url     : https://prove2.me/submissions/304c9b3b-df3f-4af2-86d8-95b1c6cf78a7

import Mathlib

theorem solution (A y : Int) (hA : A ≥ 1) (_hy : y ≥ 1) :
    16 * y < 16 * (A + y) := by
  omega
