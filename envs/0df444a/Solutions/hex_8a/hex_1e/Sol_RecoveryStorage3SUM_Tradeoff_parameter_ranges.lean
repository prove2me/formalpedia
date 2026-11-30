-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.parameter_ranges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:39:54.169825+00:00
-- url     : https://prove2.me/submissions/1e1b6361-46a0-4795-b1b4-64ca30a95c1a

import Mathlib
set_option autoImplicit false
theorem solution (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    (0 ≤ 1 / 2 - ε ∧ 1 / 2 - ε < 1) ∧ (0 ≤ 2 * ε ∧ 2 * ε ≤ 1) ∧
      (2 - (1 / 2 - ε) = 3 / 2 + ε ∧ 1 + (1 / 2 - ε) + 2 * ε = 3 / 2 + ε ∧
        2 - 2 * ε / 2 = 2 - ε) ∧
      (3 / 2 ≤ 3 / 2 + ε ∧ 3 / 2 + ε ≤ 2 ∧ 3 / 2 ≤ 2 - ε ∧ 2 - ε ≤ 2) := by
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
