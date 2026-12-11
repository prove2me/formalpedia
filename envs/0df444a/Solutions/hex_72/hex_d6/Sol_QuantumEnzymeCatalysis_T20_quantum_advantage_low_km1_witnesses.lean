-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T20_quantum_advantage_low_km1_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:03:00.283245+00:00
-- url     : https://prove2.me/submissions/e7f7b9f2-342b-4fbb-82a6-a54eb8d09836

import Mathlib

theorem solution :
    (1 * 3 < 5) ∧ (96309 * 3 < 305809) := by norm_num
