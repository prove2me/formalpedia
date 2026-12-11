-- Prove2me | solution 1 for QuantumEpidemiology.T30_waterfilling_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:20:22.359238+00:00
-- url     : https://prove2.me/submissions/2342de8f-58e8-40a2-8270-ddd9ff892a58

import Mathlib

theorem solution :
    (1 + 4 = 5) ∧ (8 - 5 = 3) ∧ (2 * 3 = 6) ∧ (3 < 6) := by norm_num
