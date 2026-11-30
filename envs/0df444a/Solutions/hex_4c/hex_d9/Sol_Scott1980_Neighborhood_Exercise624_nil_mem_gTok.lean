-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.nil_mem_gTok
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:18.812972+00:00
-- url     : https://prove2.me/submissions/114b2281-27b6-4835-bd38-7861c8fd1a4e

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution (p q : Set Str) : ([] : Str) ∈ gTok p q := Set.mem_insert _ _
end Scott1980.Neighborhood.Exercise624
