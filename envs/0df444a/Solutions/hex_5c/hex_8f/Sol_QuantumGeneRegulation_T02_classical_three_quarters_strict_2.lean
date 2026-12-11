-- Prove2me | solution 2 for QuantumGeneRegulation.T02_classical_three_quarters_strict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:03:09.360253+00:00
-- url     : https://prove2.me/submissions/8212bb38-0193-452e-b00a-e90311f61ac6

import Mathlib.Tactic

theorem solution (a g : Int) (ha : 0 < a) (hg : 0 < g) :
    4 * a < (a + 1) * (a + 1 + g) := by
  nlinarith [mul_self_nonneg (a - 1), mul_pos (by linarith : (0:Int) < a + 1) hg]
