-- Prove2me | solution 1 for QuantumChemotaxis.T22_quantum_shatters_symmetric_mixing_75pct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:02:33.440768+00:00
-- url     : https://prove2.me/submissions/dbfaf8b4-18d9-49f5-b1aa-13394a6f9603

import Mathlib.Tactic

theorem solution : 345 * 345 * 27 * 16 > 4 * 49 * 512 * 512 := by norm_num
