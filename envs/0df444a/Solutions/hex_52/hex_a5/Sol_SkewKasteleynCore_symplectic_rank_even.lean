-- Prove2me | solution 1 for SkewKasteleynCore.symplectic_rank_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:07:58.943524+00:00
-- url     : https://prove2.me/submissions/6d46d5ea-1ead-4875-856d-78706ab1cf57

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (r : Nat) : (2 * r) % 2 = 0 := by
  omega
