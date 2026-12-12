-- Prove2me | solution 2 for ImmanantMatching.twoCol_M2_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:00:12.425901+00:00
-- url     : https://prove2.me/submissions/b4d123a6-2142-4af1-b7c1-d6b89d77cbc3

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (n : Int) :
    (n - 4) ^ 2 * (n - 3) - n * ((n - 6) ^ 2 + (n - 4)) = 8 * (n - 6) := by
  grind
