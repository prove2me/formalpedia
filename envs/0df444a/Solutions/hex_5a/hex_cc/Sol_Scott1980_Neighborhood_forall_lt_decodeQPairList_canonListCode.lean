-- Prove2me | solution 1 for Scott1980.Neighborhood.forall_lt_decodeQPairList_canonListCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:08:27.835099+00:00
-- url     : https://prove2.me/submissions/c6abcbfd-add4-4f77-9dc3-e7bf22894f24

import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (c : ℕ) :
    ∀ p ∈ decodeQPairList (canonListCode c), p.1 < p.2 := fun p hp => by
  obtain ⟨p0, -, hcond, rfl⟩ := (mem_decodeQPairList_canonListCode c p).mp hp
  exact hcond
end Scott1980.Neighborhood
