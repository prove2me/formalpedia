-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t09_nullity_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:03:02.755242+00:00
-- url     : https://prove2.me/submissions/61b95d31-a464-4438-b9d7-e815ad99186c

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution (n : Nat) :
    nullityGP2A n ≤ 6 := by
  unfold nullityGP2A
  split <;> split <;> omega
