-- Prove2me | solution 2 for P2M_Scott1980_Neighborhood_Exercise516_tmList_getElem__789421f02860
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:52:14.031686+00:00
-- url     : https://prove2.me/submissions/c4dfecce-aff0-46e1-b027-ef26c80c2f38

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
open Example44 ExampleB NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution {n j : ℕ} (h : j < n) : (tmList n)[j]? = some (tm j) := by
  rw [tmList, List.getElem?_map, List.getElem?_range h]
  rfl
end Scott1980.Neighborhood.Exercise516
