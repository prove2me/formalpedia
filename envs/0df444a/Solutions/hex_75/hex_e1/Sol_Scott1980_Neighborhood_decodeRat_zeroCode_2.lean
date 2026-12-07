-- Prove2me | solution 2 for Scott1980.Neighborhood.decodeRat_zeroCode
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:49.807735+00:00
-- url     : https://prove2.me/submissions/94a3df8a-e879-4c3c-a49c-e69a6a8f01ef

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
theorem solution : decodeRat zeroCode = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
