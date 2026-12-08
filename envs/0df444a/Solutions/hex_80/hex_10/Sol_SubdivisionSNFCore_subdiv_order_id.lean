-- Prove2me | solution 1 for SubdivisionSNFCore.subdiv_order_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T04:57:10.339612+00:00
-- url     : https://prove2.me/submissions/fe940e08-9e96-4cf3-aa0d-91ec0de36fcd

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n m k : Nat) (hk : k >= 1) :
    n + (k - 1) * m + m = n + k * m := by
  have h : (k - 1) * m + 1 * m = k * m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  omega
