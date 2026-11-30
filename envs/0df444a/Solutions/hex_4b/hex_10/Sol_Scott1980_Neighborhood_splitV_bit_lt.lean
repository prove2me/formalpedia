-- Prove2me | solution 1 for Scott1980.Neighborhood.splitV_bit_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:19:53.970483+00:00
-- url     : https://prove2.me/submissions/4e223c0c-b7be-4fbb-992b-68efe2cfd512

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_1e.hex_a8.Thm_Scott1980_Neighborhood_myFirstBit_lt
import Theorems.hex_0c.hex_94.Thm_Scott1980_Neighborhood_splitV_mask_nonempty

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) : splitVBit n < 2 ^ (splitVMinLevel n + 1) :=
  myFirstBit_lt (splitV_mask_nonempty n)
end Scott1980.Neighborhood
