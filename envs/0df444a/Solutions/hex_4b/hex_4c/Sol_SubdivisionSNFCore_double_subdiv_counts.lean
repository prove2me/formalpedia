-- Prove2me | solution 1 for SubdivisionSNFCore.double_subdiv_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:04:00.612182+00:00
-- url     : https://prove2.me/submissions/a4bb2f40-b8f5-4c69-afba-51dc2f40509b

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (n m r : Nat) (hr : r >= 1) :
    (n + (2 * r - 1) * m) + 2 * r * m = n + (4 * r - 1) * m := by
  have h1 : (2 * r - 1) * m + 2 * r * m = ((2 * r - 1) + 2 * r) * m := by
    rw [← Nat.add_mul]
  rw [Nat.add_assoc, h1]
  have h2 : 2 * r - 1 + 2 * r = 4 * r - 1 := by omega
  rw [h2]
