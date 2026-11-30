-- Prove2me | solution 1 for Scott1980.Neighborhood.presentedIntervals_decodeQPairList_combineCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:45.356126+00:00
-- url     : https://prove2.me/submissions/7d5beae0-3861-49b8-9af2-988e529b85a1

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_15.hex_5a.Thm_Scott1980_Neighborhood_mem_decodeQPairList_combineCode
import Theorems.hex_b8.hex_8a.Thm_Scott1980_Neighborhood_presentedIntervals_congr
import Theorems.hex_a2.hex_24.Thm_Scott1980_Neighborhood_mem_combineIntervals

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (c1 c2 : ℕ) :
    presentedIntervals (decodeQPairList (combineCode c1 c2))
      = presentedIntervals (decodeQPairList c1) ∩ presentedIntervals (decodeQPairList c2) := by
  rw [presentedIntervals_inter]
  apply presentedIntervals_congr
  intro p
  rw [mem_decodeQPairList_combineCode, mem_combineIntervals]
end Scott1980.Neighborhood
