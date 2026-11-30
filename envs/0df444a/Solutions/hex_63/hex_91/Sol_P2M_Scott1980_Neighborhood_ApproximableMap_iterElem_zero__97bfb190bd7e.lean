-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_ApproximableMap_iterElem_zero__97bfb190bd7e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:57:26.675134+00:00
-- url     : https://prove2.me/submissions/97508212-c7d0-42d0-88ed-6c97444870df

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
import Theorems.hex_ca.hex_f9.Thm_Scott1980_Neighborhood_ApproximableMap_iterElem_eq_iterate


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) : f.iterElem 0 = V.bot := by
  rw [iterElem_eq_iterate, Function.iterate_zero_apply]
end Scott1980.Neighborhood.ApproximableMap
