-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t02_dist_rank_null_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:55:25.194288+00:00
-- url     : https://prove2.me/submissions/a4ebaaf6-6f48-45b3-9ca7-693f00b8f490

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution (n : Nat) (hn : 1 ≤ n) :
    hadDistRankGe8 n + hadDistNullGe8 n = hadGraphOrder n := by
  unfold hadDistRankGe8 hadDistNullGe8 hadGraphOrder
  omega
