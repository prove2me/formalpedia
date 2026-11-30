-- Prove2me | solution 1 for Scott1980.Neighborhood.canonCode_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:03:42.574353+00:00
-- url     : https://prove2.me/submissions/5f1b8aad-1206-4925-ac35-7242939f560b

import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Theorems.hex_1e.hex_e7.Thm_Scott1980_Neighborhood_decodeQPairList_canonCode_ne_nil
import Theorems.hex_0d.hex_04.Thm_Domain_Recursive_decodeList_zero


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (c : ℕ) : canonCode c ≠ 0 := by
  intro h
  exact decodeQPairList_canonCode_ne_nil c (by rw [h]; unfold decodeQPairList; rw [decodeList_zero]; rfl)
end Scott1980.Neighborhood
