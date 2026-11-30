-- Prove2me | solution 1 for Scott1980.Neighborhood.splitU_mid_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:10:25.999323+00:00
-- url     : https://prove2.me/submissions/3d45e623-ae13-4025-895d-320b72f38135

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Theorems.hex_2d.hex_b8.Thm_Scott1980_Neighborhood_splitU_p0_lt
import Theorems.hex_0d.hex_db.Thm_P2M_Scott1980_Neighborhood_decodeRat_ratMidCode__52a837be0762


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) :
    decodeRat (splitMidCode n) < (decodeRatPair (firstElemCode (canonCode n))).2 := by
  show decodeRat (splitMidCode n) < decodeRat (firstElemCode (canonCode n)).unpair.2
  unfold splitMidCode
  rw [decodeRat_ratMidCode']
  have h := splitU_p0_lt n
  unfold decodeRatPair at h
  exact add_div_two_lt_right.mpr h
end Scott1980.Neighborhood
