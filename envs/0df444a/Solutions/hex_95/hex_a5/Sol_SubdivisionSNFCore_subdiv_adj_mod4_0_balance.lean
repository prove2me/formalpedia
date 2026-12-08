-- Prove2me | solution 1 for SubdivisionSNFCore.subdiv_adj_mod4_0_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:02:08.370498+00:00
-- url     : https://prove2.me/submissions/8a32d1ef-6853-4087-8573-236df1410a6e

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n m c k : Nat)
    (hk : k >= 4) (hc : c <= n) (hm : n - c <= m) :
    (k - 2) * m + 2 * (n - c) + (m + 2 * c - n) = n + (k - 1) * m := by
  have h : (k - 2) * m + m = (k - 1) * m := by
    calc (k - 2) * m + m
        = (k - 2) * m + 1 * m := by rw [Nat.one_mul]
      _ = (k - 2 + 1) * m := by rw [← Nat.add_mul]
      _ = (k - 1) * m := by congr 1; omega
  omega
