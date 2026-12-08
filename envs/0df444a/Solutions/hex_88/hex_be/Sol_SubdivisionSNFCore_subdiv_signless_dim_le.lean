-- Prove2me | solution 1 for SubdivisionSNFCore.subdiv_signless_dim_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:05:40.412955+00:00
-- url     : https://prove2.me/submissions/b8525d54-2bd9-44dc-9399-153d79657d02

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n m cb k : Nat)
    (_hk : k >= 1) (hcb : cb <= n) (hm : n - cb <= m) (hble : m - (n - cb) <= n - cb) :
    (k - 1) * m + ((n - cb) - (m - (n - cb))) + (m - (n - cb)) + cb = n + (k - 1) * m := by
  omega
