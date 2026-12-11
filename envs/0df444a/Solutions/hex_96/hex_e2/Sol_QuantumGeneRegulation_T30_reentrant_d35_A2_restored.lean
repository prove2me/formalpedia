-- Prove2me | solution 1 for QuantumGeneRegulation.T30_reentrant_d35_A2_restored
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:08:25.28734+00:00
-- url     : https://prove2.me/submissions/75324b0a-099f-4938-8ebe-1d51652d9728

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    (84 * 4 > 3 * 109) ∧ (84 * 4 = 336) ∧ (3 * 109 = 327) := by
  norm_num
