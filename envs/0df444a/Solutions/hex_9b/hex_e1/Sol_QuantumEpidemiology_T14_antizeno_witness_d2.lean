-- Prove2me | solution 1 for QuantumEpidemiology.T14_antizeno_witness_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:23:34.984306+00:00
-- url     : https://prove2.me/submissions/7cd6cd06-cd93-4039-a526-9e9fc8df3d8b

import Mathlib.Tactic

theorem solution :
    (4 * 1 * 0 = 0) ∧
    (4 * 1 * 1 = 2 * 1 * (1 + 1)) ∧
    (2 * (4 * 1 * 3) = 3 * (2 * 1 * (1 + 3))) := by norm_num
