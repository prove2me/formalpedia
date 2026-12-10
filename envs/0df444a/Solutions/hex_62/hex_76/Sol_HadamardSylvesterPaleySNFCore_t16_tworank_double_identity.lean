-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t16_tworank_double_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:58:58.187198+00:00
-- url     : https://prove2.me/submissions/4d1a9e8a-fc4c-4c87-bd00-bb978606bd09

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution (r n : Nat) (hr : r ≤ 2 * n) :
    2 * r + 2 * (2 * n - r) = hadGraphOrder n := by
  unfold hadGraphOrder
  omega
