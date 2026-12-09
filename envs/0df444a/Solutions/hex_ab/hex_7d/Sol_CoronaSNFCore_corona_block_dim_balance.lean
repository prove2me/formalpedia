-- Prove2me | solution 1 for CoronaSNFCore.corona_block_dim_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:08:36.33014+00:00
-- url     : https://prove2.me/submissions/1d6dbde8-4957-4c76-be69-f3cd44bee434

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (n m k : Nat) (hk : 2 <= k) :
    n + m * (k - 2) + 2 * m = n + m * k := by
  have hk2 : k = (k - 2) + 2 := by omega
  conv => rhs; rw [hk2]
  rw [Nat.mul_add, Nat.mul_comm m 2]
  omega
