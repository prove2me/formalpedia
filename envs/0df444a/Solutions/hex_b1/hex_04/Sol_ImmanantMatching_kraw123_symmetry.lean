-- Prove2me | solution 1 for ImmanantMatching.kraw123_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:59:27.300933+00:00
-- url     : https://prove2.me/submissions/169228d3-efdb-475e-8597-ec61f7b96575

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (N k : Int) :
    kraw1 N (N - k) = -kraw1 N k ∧
    kraw2Scaled N (N - k) = kraw2Scaled N k ∧
    kraw3Scaled N (N - k) = -kraw3Scaled N k := by
  unfold kraw1 kraw2Scaled kraw3Scaled
  grind
