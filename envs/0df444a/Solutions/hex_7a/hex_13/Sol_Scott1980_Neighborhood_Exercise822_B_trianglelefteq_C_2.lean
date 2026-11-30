-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise822.B_trianglelefteq_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:06:28.688113+00:00
-- url     : https://prove2.me/submissions/65c8d5a5-5a10-4e6a-94d4-d020a4169237

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_3a.hex_f7.Def_Scott1980_Neighborhood_Exercise822
import Theorems.hex_f7.hex_66.Thm_Scott1980_Neighborhood_Exercise822_B_subsystem_C
import Theorems.hex_83.hex_44.Thm_Scott1980_Neighborhood_Subsystem_trianglelefteq


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB Example44 Example62
open Scott1980.Neighborhood.Exercise822
namespace Scott1980.Neighborhood.Exercise822
theorem _root_.solution : B ⊴ C :=
  Subsystem.trianglelefteq B_subsystem_C
end Scott1980.Neighborhood.Exercise822
