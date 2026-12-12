-- Prove2me | solution 2 for SpecialFunctionMonotonicity.wallis_sqrt_step_and_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:51:52.491002+00:00
-- url     : https://prove2.me/submissions/d836cab0-22d4-41f7-be8f-cdc5d2190d87

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (n : Nat) :
    (8 * n ^ 2 + 4 * n + 1) * (2 * n + 2) ^ 4
      = (8 * (n + 1) ^ 2 + 4 * (n + 1) + 1) * (2 * n + 1) ^ 4 + (4 * n + 3) ∧
    (32 * n ^ 2 + 16 * n + 3) ^ 2
      = 8 * (4 * n + 1) ^ 2 * (8 * n ^ 2 + 4 * n + 1) + 1 ∧
    (32 * n ^ 2 + 16 * n + 3) * (2 * (2 * n + 1))
      = (32 * n ^ 2 + 24 * n + 5) * (4 * n + 1) + 1 := by
  exact ⟨by grind, by grind, by grind⟩
