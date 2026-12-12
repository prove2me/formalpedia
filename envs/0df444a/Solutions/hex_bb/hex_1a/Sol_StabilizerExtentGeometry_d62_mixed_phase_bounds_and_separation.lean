-- Prove2me | solution 1 for StabilizerExtentGeometry.d62_mixed_phase_bounds_and_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:06:34.432714+00:00
-- url     : https://prove2.me/submissions/4e321fa1-42b9-4900-85d7-b009d2bf4630

import Mathlib.Tactic

theorem solution :
    10 * 10 + 6 * 6 < 200 ∧
    8 * 8 + 8 * 8 < 200 ∧
    6 * 6 + 10 * 10 < 200 ∧
    196 < 200 ∧
    32 * 5 < 12 * 15 := by
  norm_num
