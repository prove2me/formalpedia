-- Prove2me | solution 2 for ImmanantMatching.staircase_gamma_k_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:55:42.846516+00:00
-- url     : https://prove2.me/submissions/9fdbee24-d508-4aaf-9a4c-873ed467c420

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s w : Int) (k : Nat) :
    ffStep2 (2 * w) (k + 1) * ffStep2 (2 * w + 2 * s - 1) (k + 1) =
    ffStep2 (2 * w) k * ffStep2 (2 * w + 2 * s - 1) k *
      (2 * (w - k) * (2 * (w - k) + 2 * s - 1)) := by
  simp [ffStep2]
  grind
