-- Prove2me | solution 1 for ImmanantMatching.frobenius_gamma12_trivial_rep
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:01:21.419067+00:00
-- url     : https://prove2.me/submissions/d883d39e-5574-4b20-87e9-9a16baaa12f2

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (n : Int) :
    let twoC1 := n * (n - 1)
    let sixC2 := n * (n - 1) * (2 * n - 1)
    (twoC1 = n * (n - 1)) ∧
      (twoC1 ^ 2 - 2 * sixC2 + 4 * n * (n - 1) = n * (n - 1) * (n - 2) * (n - 3)) := by
  dsimp only
  grind
