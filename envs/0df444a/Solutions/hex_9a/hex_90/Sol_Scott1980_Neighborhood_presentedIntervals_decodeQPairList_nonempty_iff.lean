-- Prove2me | solution 1 for Scott1980.Neighborhood.presentedIntervals_decodeQPairList_nonempty_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:11.131231+00:00
-- url     : https://prove2.me/submissions/924e1be0-6c62-48fe-934a-b78de7c0eab9

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_12.hex_a4.Thm_Scott1980_Neighborhood_mem_decodeQPairList
import Theorems.hex_20.hex_33.Thm_Scott1980_Neighborhood_presentedIntervals_nonempty_iff
import Theorems.hex_38.hex_39.Thm_Scott1980_Neighborhood_qpNonemptyChar_eq_one_iff

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (c : ℕ) :
    (presentedIntervals (decodeQPairList c)).Nonempty ↔ qpNonemptyChar c = 1 := by
  rw [presentedIntervals_nonempty_iff, qpNonemptyChar_eq_one_iff]
  constructor
  · rintro ⟨p, hp, hlt⟩
    obtain ⟨e, he, rfl⟩ := (mem_decodeQPairList c p).mp hp
    exact ⟨e, he, hlt⟩
  · rintro ⟨e, he, hlt⟩
    exact ⟨decodeRatPair e, (mem_decodeQPairList c (decodeRatPair e)).mpr ⟨e, he, rfl⟩, hlt⟩
end Scott1980.Neighborhood
