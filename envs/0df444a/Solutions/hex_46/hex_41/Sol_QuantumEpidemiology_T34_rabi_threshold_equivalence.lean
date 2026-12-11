-- Prove2me | solution 1 for QuantumEpidemiology.T34_rabi_threshold_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:20:21.726505+00:00
-- url     : https://prove2.me/submissions/441be1de-dfd2-4885-b02a-6721bab41175

import Mathlib

theorem solution (c g w2 : Int) :
    2 * (g * g * g - c * (g * g) + w2 * g) - c * w2 =
      2 * g * (g * g + w2) - c * (2 * (g * g) + w2) := by ring
