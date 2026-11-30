-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.Ssys_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:21.605622+00:00
-- url     : https://prove2.me/submissions/e2905cc6-5fe8-4739-8de2-c0dd3c9b2a8a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution : Ssys.master = Set.univ := rfl
end Scott1980.Neighborhood.Exercise722
