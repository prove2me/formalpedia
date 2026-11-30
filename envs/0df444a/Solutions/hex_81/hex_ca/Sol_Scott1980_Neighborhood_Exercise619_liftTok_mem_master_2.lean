-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise619.liftTok_mem_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:47:05.807127+00:00
-- url     : https://prove2.me/submissions/48ed7547-1dfd-40f0-8bc6-1932ad853fc1

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution : (liftTok D hD).mem (liftTokMaster D) := Or.inl rfl
end Scott1980.Neighborhood.Exercise619
