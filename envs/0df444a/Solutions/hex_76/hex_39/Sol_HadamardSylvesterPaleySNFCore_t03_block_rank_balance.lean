-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t03_block_rank_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:55:36.942506+00:00
-- url     : https://prove2.me/submissions/df8c8811-a531-4802-a991-3e76ccf0976d

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution (n : Nat) (hn : 1 ≤ n) :
    (n + 1) + (n - 1) = 2 * n := by
  omega
