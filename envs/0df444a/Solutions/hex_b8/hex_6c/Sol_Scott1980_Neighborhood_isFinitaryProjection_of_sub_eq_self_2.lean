-- Prove2me | solution 2 for Scott1980.Neighborhood.isFinitaryProjection_of_sub_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:34.25714+00:00
-- url     : https://prove2.me/submissions/6c6e504b-ce83-4bbf-bca4-c623b3b2d9a7

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Theorems.hex_e4.hex_5f.Thm_Scott1980_Neighborhood_Subsystem_isFinitaryProjection_retractionOfSubsystem
import Theorems.hex_2d.hex_85.Thm_Scott1980_Neighborhood_fixedNbhd_subsystem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution {f : ApproximableMap E E} (h : sub f = f) :
    IsFinitaryProjection f := by
  rw [← h]
  exact Subsystem.isFinitaryProjection_retractionOfSubsystem (fixedNbhd_subsystem f)
end Scott1980.Neighborhood
