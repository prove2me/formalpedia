-- Prove2me | solution 1 for ImmanantMatching.kraw1_even_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:58:53.870859+00:00
-- url     : https://prove2.me/submissions/3308593d-e605-4af4-ae2d-bd7ddebedb71

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (m : Int) :
    kraw1 (2 * m - 1) m = -1 ∧ (∀ k : Int, k ≤ m - 1 → kraw1 (2 * m - 1) k ≥ 1) := by
  unfold kraw1
  constructor
  · omega
  · intro k hk; omega
