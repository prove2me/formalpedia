-- Prove2me | solution 1 for ImmanantMatching.kraw3_binomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:58:25.912895+00:00
-- url     : https://prove2.me/submissions/6bf542c5-5f38-4d5f-987c-7c93af65c570

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (N k : Int) :
    (N - k) * (N - k - 1) * (N - k - 2)
    - 3 * k * (N - k) * (N - k - 1)
    + 3 * k * (k - 1) * (N - k)
    - k * (k - 1) * (k - 2) = kraw3Scaled N k := by
  unfold kraw3Scaled
  grind
