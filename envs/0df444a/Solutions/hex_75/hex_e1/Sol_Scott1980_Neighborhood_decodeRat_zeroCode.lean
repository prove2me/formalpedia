-- Prove2me | solution 1 for Scott1980.Neighborhood.decodeRat_zeroCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:29.341305+00:00
-- url     : https://prove2.me/submissions/0e756eef-b7ba-47f2-be2e-d19d050720ad

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_d5.hex_02.Thm_Scott1980_Neighborhood_decodeRat_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : decodeRat zeroCode = 0 := by
  rw [decodeRat_eq]; norm_num [zeroCode, qNumP, qNumN, qDen, unpair_pair]
end Scott1980.Neighborhood
