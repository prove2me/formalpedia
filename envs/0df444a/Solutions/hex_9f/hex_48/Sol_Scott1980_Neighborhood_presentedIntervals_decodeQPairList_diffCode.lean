-- Prove2me | solution 1 for Scott1980.Neighborhood.presentedIntervals_decodeQPairList_diffCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:54.610438+00:00
-- url     : https://prove2.me/submissions/e7c155b2-c912-47c5-86b1-91f75c891b1a

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_b8.hex_8a.Thm_Scott1980_Neighborhood_presentedIntervals_congr
import Theorems.hex_cd.hex_f8.Thm_Scott1980_Neighborhood_mem_decodeQPairList_diffCode
import Theorems.hex_a1.hex_bf.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_flatMap_diffAllCode
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (c1 c2 : ℕ) :
    presentedIntervals (decodeQPairList (diffCode c1 c2))
      = presentedIntervals (decodeQPairList c1) \ presentedIntervals (decodeQPairList c2) := by
  rw [presentedIntervals_congr
      (fun p => (mem_decodeQPairList_diffCode c1 c2 p).trans (List.mem_flatMap).symm),
    presentedIntervals_decodeQPairList_flatMap_diffAllCode]
  rfl
end Scott1980.Neighborhood
