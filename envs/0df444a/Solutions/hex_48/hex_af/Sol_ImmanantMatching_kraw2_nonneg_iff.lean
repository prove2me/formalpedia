-- Prove2me | solution 1 for ImmanantMatching.kraw2_nonneg_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:59:10.483902+00:00
-- url     : https://prove2.me/submissions/4f6a0c9a-3d73-4a0c-a3e6-c0ba526e24bc

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (N k : Int) : kraw2Scaled N k ≥ 0 ↔ (N - 2 * k) ^ 2 ≥ N := by
  unfold kraw2Scaled; omega
