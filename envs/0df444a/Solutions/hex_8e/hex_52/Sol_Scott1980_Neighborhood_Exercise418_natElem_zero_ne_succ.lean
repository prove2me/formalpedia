-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise418.natElem_zero_ne_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:16:23.213387+00:00
-- url     : https://prove2.me/submissions/b9df406c-a072-4315-bbc4-2fc1fef6448d

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_5f.hex_ce.Def_Scott1980_Neighborhood_Exercise418
import Theorems.hex_09.hex_64.Thm_Scott1980_Neighborhood_Exercise418_natElem_injective
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise418
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Example43
namespace Scott1980.Neighborhood.Exercise418
theorem _root_.solution (k : ℕ) : natElem 0 ≠ natElem (k + 1) := fun h =>
  Nat.succ_ne_zero k (natElem_injective h).symm
end Scott1980.Neighborhood.Exercise418
