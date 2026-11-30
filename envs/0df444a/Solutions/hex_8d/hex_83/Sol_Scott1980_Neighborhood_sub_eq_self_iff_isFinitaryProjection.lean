-- Prove2me | solution 1 for Scott1980.Neighborhood.sub_eq_self_iff_isFinitaryProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:09.464645+00:00
-- url     : https://prove2.me/submissions/1a2196c8-442a-4cf7-9b08-4a2420253507

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Theorems.hex_b8.hex_6c.Thm_Scott1980_Neighborhood_isFinitaryProjection_of_sub_eq_self
import Theorems.hex_78.hex_09.Thm_Scott1980_Neighborhood_sub_eq_self_of_isFinitaryProjection

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution {f : ApproximableMap E E} :
    sub f = f ↔ IsFinitaryProjection f :=
  ⟨isFinitaryProjection_of_sub_eq_self, sub_eq_self_of_isFinitaryProjection⟩
end Scott1980.Neighborhood
