-- Prove2me | solution 1 for SpecialFunctionMonotonicity.wallis_sqrt_step_and_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:08:40.791278+00:00
-- url     : https://prove2.me/submissions/6d708425-926a-4a32-8696-3df1137850ea

import Mathlib.Tactic

theorem solution (n : Nat) :
    (8 * n ^ 2 + 4 * n + 1) * (2 * n + 2) ^ 4
      = (8 * (n + 1) ^ 2 + 4 * (n + 1) + 1) * (2 * n + 1) ^ 4 + (4 * n + 3) ∧
    (32 * n ^ 2 + 16 * n + 3) ^ 2
      = 8 * (4 * n + 1) ^ 2 * (8 * n ^ 2 + 4 * n + 1) + 1 ∧
    (32 * n ^ 2 + 16 * n + 3) * (2 * (2 * n + 1))
      = (32 * n ^ 2 + 24 * n + 5) * (4 * n + 1) + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring
