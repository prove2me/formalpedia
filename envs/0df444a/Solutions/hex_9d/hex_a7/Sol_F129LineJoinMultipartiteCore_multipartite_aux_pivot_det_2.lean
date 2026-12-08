-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.multipartite_aux_pivot_det
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:32:23.953898+00:00
-- url     : https://prove2.me/submissions/b8e7e522-dfe5-4717-9f2a-356f2a5a2e63

import Mathlib.Tactic.Ring

theorem solution (d m : Int) :
    d * (m * d) - (-(m - 1) * d) * (-d) = d * d := by
  ring
