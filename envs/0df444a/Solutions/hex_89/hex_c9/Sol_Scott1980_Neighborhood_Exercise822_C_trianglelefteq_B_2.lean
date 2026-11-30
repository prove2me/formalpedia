-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise822.C_trianglelefteq_B
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:06:45.833587+00:00
-- url     : https://prove2.me/submissions/3cd0f3e5-222b-4f06-a0e6-7f4f2f600820

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_3a.hex_f7.Def_Scott1980_Neighborhood_Exercise822
import Theorems.hex_81.hex_26.Thm_P2M_Scott1980_Neighborhood_Exercise822_C_isomorphic_D__3b2a9221c77b

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB Example44 Example62
open Scott1980.Neighborhood.Exercise822
namespace Scott1980.Neighborhood.Exercise822
theorem _root_.solution : C ⊴ B := ⟨D', D'_subsystem_B, C_isomorphic_D'⟩
end Scott1980.Neighborhood.Exercise822
