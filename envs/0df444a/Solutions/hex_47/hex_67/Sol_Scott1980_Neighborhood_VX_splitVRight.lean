-- Prove2me | solution 1 for Scott1980.Neighborhood.VX_splitVRight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:24:04.45637+00:00
-- url     : https://prove2.me/submissions/3938a550-39a8-4f67-9672-b8662e590fb4

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_68.hex_5f.Thm_Scott1980_Neighborhood_splitV_right_nonempty

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) :
    VX (splitVRight n) =
      levelSet (splitVMinLevel n + 1) (myClearBit (splitVUpsampled n) (splitVBit n)) := by
  have hne : (levelSet (splitVRight n).unpair.1 (splitVRight n).unpair.2).Nonempty := by
    unfold splitVRight
    rw [unpair_pair_fst, unpair_pair_snd]
    exact splitV_right_nonempty n
  show levelSet (canonIdx (splitVRight n)).unpair.1 (canonIdx (splitVRight n)).unpair.2 = _
  rw [canonIdx_eq_self_of_nonempty hne]
  unfold splitVRight
  rw [unpair_pair_fst, unpair_pair_snd]
end Scott1980.Neighborhood
