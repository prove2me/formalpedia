-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:50:02.171422+00:00
-- url     : https://prove2.me/submissions/70f0e049-a1f6-41f8-88f2-08480b7fb454

import Mathlib

set_option autoImplicit false

theorem solution (ε n : ℝ) (hn : 0 < n) :
    n ^ (2 - (1 / 2 - ε)) + n ^ (1 + (1 / 2 - ε) + 2 * ε) = 2 * n ^ (3 / 2 + ε) ∧
      n ^ (2 - 2 * ε / 2) = n ^ (2 - ε) := by
  have e1 : (2 : ℝ) - (1 / 2 - ε) = 3 / 2 + ε := by ring
  have e2 : (1 : ℝ) + (1 / 2 - ε) + 2 * ε = 3 / 2 + ε := by ring
  have e3 : (2 : ℝ) - 2 * ε / 2 = 2 - ε := by ring
  refine ⟨?_, by rw [e3]⟩
  rw [e1, e2]
  ring
