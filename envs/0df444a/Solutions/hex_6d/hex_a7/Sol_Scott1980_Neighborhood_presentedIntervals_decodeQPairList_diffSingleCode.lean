-- Prove2me | solution 1 for Scott1980.Neighborhood.presentedIntervals_decodeQPairList_diffSingleCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:44:46.567136+00:00
-- url     : https://prove2.me/submissions/b8ec3cfd-659f-417d-956a-548dd3ca4fc7

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_b8.hex_8a.Thm_Scott1980_Neighborhood_presentedIntervals_congr
import Theorems.hex_f4.hex_34.Thm_Scott1980_Neighborhood_presentedIntervals_diffSingleList
import Theorems.hex_59.hex_0c.Thm_Scott1980_Neighborhood_mem_decodeQPairList_diffSingleCode

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (accL q : ℕ) :
    presentedIntervals (decodeQPairList (diffSingleCode accL q))
      = presentedIntervals (decodeQPairList accL) \ Set.Ico (decodeRatPair q).1 (decodeRatPair q).2 := by
  rw [presentedIntervals_congr (mem_decodeQPairList_diffSingleCode accL q), presentedIntervals_diffSingleList]
end Scott1980.Neighborhood
