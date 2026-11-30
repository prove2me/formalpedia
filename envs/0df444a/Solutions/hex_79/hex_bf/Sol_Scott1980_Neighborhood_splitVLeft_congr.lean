-- Prove2me | solution 1 for Scott1980.Neighborhood.splitVLeft_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:18:50.486976+00:00
-- url     : https://prove2.me/submissions/2ab050c0-0300-4c87-b544-38b0bc28b0d6

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_85.hex_37.Thm_Scott1980_Neighborhood_splitVLeft_eq_of_congr

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution {n n' : ℕ} (hn : VX n = VX n') :
    VX (splitVLeft n) = VX (splitVLeft n') := by
  rw [splitVLeft_eq_of_congr hn]
end Scott1980.Neighborhood
