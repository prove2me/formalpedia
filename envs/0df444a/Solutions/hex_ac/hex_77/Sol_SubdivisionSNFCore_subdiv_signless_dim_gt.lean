-- Prove2me | solution 1 for SubdivisionSNFCore.subdiv_signless_dim_gt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:07:08.706303+00:00
-- url     : https://prove2.me/submissions/6d112219-6e64-448b-af15-98d67bf5f8a2

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n m cb k : Nat)
    (hk : k >= 3) (hcb : cb <= n) (hm : n - cb <= m) (_hbgt : n - cb <= m - (n - cb)) :
    (k - 2) * m + 2 * (n - cb) + (m - (n - cb)) + cb = n + (k - 1) * m := by
  have h : (k - 2) * m + m = (k - 1) * m := by
    calc (k - 2) * m + m
        = (k - 2) * m + 1 * m := by rw [Nat.one_mul]
      _ = (k - 2 + 1) * m := by rw [← Nat.add_mul]
      _ = (k - 1) * m := by congr 1; omega
  omega
