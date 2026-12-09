-- Prove2me | solution 1 for SimplicialHodgeSNFCore.mpoint_block_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:09:55.313268+00:00
-- url     : https://prove2.me/submissions/a42b0ea2-6c25-4238-9e72-15fd8a560fe7

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (m r : Nat) (hm : 2 <= m) :
    r + (m - 2) * r + r = m * r := by
  have h1 : m = (m - 2) + 2 := by omega
  conv => rhs; rw [h1]
  rw [Nat.add_mul]
  omega
