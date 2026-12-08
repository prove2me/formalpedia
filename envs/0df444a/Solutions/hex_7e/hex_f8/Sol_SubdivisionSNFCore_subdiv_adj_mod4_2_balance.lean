-- Prove2me | solution 1 for SubdivisionSNFCore.subdiv_adj_mod4_2_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:00:24.146571+00:00
-- url     : https://prove2.me/submissions/95bbbbe2-136c-4a13-aa57-f5551f6f3b77

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n m cb co k : Nat)
    (hk : k >= 2) (hc1 : cb + co <= n) (hm : n - cb <= m) :
    (k - 2) * m + 2 * (n - cb - co) + 2 * co + (m + 2 * cb - n) = n + (k - 1) * m := by
  have h : (k - 2) * m + m = (k - 1) * m := by
    calc (k - 2) * m + m
        = (k - 2) * m + 1 * m := by rw [Nat.one_mul]
      _ = (k - 2 + 1) * m := by rw [← Nat.add_mul]
      _ = (k - 1) * m := by congr 1; omega
  omega
