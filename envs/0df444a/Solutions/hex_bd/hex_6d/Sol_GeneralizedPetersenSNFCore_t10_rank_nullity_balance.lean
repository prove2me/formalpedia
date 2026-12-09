-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t10_rank_nullity_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:03:19.158992+00:00
-- url     : https://prove2.me/submissions/0146ceb6-a429-4287-b7e2-0eaf5b537cc8

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN
import Theorems.hex_b1.hex_5e.Thm_GeneralizedPetersenSNFCore_t09_nullity_bounds

open GeneralizedPetersenSNFCore

theorem solution (n : Nat) (hn : n ≥ 5) :
    gp2RankA n + nullityGP2A n = 2 * n := by
  unfold gp2RankA
  have hb : nullityGP2A n ≤ 6 := t09_nullity_bounds n
  omega
