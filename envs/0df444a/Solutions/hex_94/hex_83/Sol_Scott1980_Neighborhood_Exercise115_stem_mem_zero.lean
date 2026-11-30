-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise115.stem_mem_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:57:08.747546+00:00
-- url     : https://prove2.me/submissions/f0e4a33d-8567-4916-b7e9-3badc86eaf16

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : stem.mem {0} := Or.inr (Or.inr ⟨0, rfl⟩)
end Scott1980.Neighborhood.Exercise115
