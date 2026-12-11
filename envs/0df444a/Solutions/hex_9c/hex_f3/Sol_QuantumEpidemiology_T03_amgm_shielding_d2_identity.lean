-- Prove2me | solution 1 for QuantumEpidemiology.T03_amgm_shielding_d2_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:20:24.204651+00:00
-- url     : https://prove2.me/submissions/11ad26b9-a153-4d9c-9302-5c1a5a0f689b

import Mathlib

theorem solution (l1 l2 : Int) :
    (l1 + l2) * (l1 + l2) - 4 * (l1 * l2) = (l1 - l2) * (l1 - l2) := by ring
