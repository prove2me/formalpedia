-- Prove2me | solution 1 for QuantumChemotaxis.T08_witness_above_one_fifth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:58:49.205628+00:00
-- url     : https://prove2.me/submissions/554e8c3a-99f6-4844-b9ed-e8940ce17089

import Mathlib

theorem solution :
    5 * 1 > 4 ∧ 1668 * 4 > 3 * 2197 := by norm_num
