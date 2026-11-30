-- Prove2me | solution 2 for P2M_Scott1980_Neighborhood_Exercise822_C_isomorphic_D__3b2a9221c77b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:55.353663+00:00
-- url     : https://prove2.me/submissions/af9c3bfc-b317-434f-bb67-7fa053ed2172

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_3a.hex_f7.Def_Scott1980_Neighborhood_Exercise822

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB Example44 Example62
open Scott1980.Neighborhood.Exercise822
namespace Scott1980.Neighborhood.Exercise822
theorem _root_.solution : C ≅ᴰ D' := ⟨cdEquiv⟩
end Scott1980.Neighborhood.Exercise822
