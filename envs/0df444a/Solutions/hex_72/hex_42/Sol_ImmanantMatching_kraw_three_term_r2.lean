-- Prove2me | solution 1 for ImmanantMatching.kraw_three_term_r2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:59:43.994042+00:00
-- url     : https://prove2.me/submissions/509dc30b-82e0-4731-95e5-c3124be36017

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (N k : Int) :
    kraw3Scaled N k = (N - 2 * k) * kraw2Scaled N k - 2 * (N - 1) * kraw1 N k := by
  unfold kraw1 kraw2Scaled kraw3Scaled
  grind
