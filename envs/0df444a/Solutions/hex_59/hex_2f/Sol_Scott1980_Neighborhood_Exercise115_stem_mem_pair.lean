-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise115.stem_mem_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:57.757493+00:00
-- url     : https://prove2.me/submissions/9982ed60-3642-4e13-b6c2-8656b28eba1a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : stem.mem {0, 1} := Or.inr (Or.inl rfl)
end Scott1980.Neighborhood.Exercise115
