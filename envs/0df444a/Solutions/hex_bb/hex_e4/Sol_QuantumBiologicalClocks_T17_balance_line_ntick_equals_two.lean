-- Prove2me | solution 1 for QuantumBiologicalClocks.T17_balance_line_ntick_equals_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:11:43.65651+00:00
-- url     : https://prove2.me/submissions/14d9e1e9-2176-4981-aa99-22331c3f0a1b

import Mathlib.Tactic

theorem solution :
    4 * (1 + 1) = 2 * (1 + 3 * 1) := by
  first | omega | nlinarith [sq_nonneg 1] | (constructor <;> omega) | norm_num
