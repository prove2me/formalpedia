-- Prove2me | solution 2 for ImmanantMatching.kraw2_nonneg_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:00:54.799764+00:00
-- url     : https://prove2.me/submissions/81c66d1c-6641-48b7-9da8-0a99e0e74d0e

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Mathlib

open ImmanantMatching

theorem solution (N k : Int) : kraw2Scaled N k ≥ 0 ↔ (N - 2 * k) ^ 2 ≥ N := by
  unfold kraw2Scaled; constructor <;> intro h <;> linarith
