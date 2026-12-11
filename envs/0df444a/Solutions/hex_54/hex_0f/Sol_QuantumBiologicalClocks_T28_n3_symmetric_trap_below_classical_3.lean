-- Prove2me | solution 1 for QuantumBiologicalClocks.T28_n3_symmetric_trap_below_classical_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:11:36.720503+00:00
-- url     : https://prove2.me/submissions/daf9321e-9270-4964-9032-2e21a9ca0978

import Mathlib.Tactic

theorem solution :
    92 < 3 * 43 := by
  first | omega | nlinarith [sq_nonneg 1] | (constructor <;> omega) | norm_num
