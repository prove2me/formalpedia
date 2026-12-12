-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.ud_square_energy_duality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:11:54.703133+00:00
-- url     : https://prove2.me/submissions/9da6d885-73df-4c82-894a-1201e2ab2c38

import Mathlib

theorem solution (sp sm d m n : Int) (hsum : sp + sm = 2 * d * m) :
    d * (n - 1) ≤ sm ↔ sp ≤ d * (2 * m - n + 1) := by
  constructor <;> intro h <;> nlinarith
