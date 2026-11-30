-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise115.stem_mem_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:56:40.857311+00:00
-- url     : https://prove2.me/submissions/a7574865-6efe-4d26-9abc-4c7e78299d14

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : stem.mem Set.univ := Or.inl rfl
end Scott1980.Neighborhood.Exercise115
