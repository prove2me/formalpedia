-- Prove2me | solution 1 for Scott1980.Neighborhood.decodeRat_oneCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:30.129891+00:00
-- url     : https://prove2.me/submissions/72b7bd3e-089c-4a28-b203-5ab24c22caa7

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_d5.hex_02.Thm_Scott1980_Neighborhood_decodeRat_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : decodeRat oneCode = 1 := by
  rw [decodeRat_eq]; norm_num [oneCode, qNumP, qNumN, qDen, unpair_pair]
end Scott1980.Neighborhood
