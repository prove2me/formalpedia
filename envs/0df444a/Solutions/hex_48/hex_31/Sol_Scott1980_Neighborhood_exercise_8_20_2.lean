-- Prove2me | solution 2 for Scott1980.Neighborhood.exercise_8_20
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:51.470138+00:00
-- url     : https://prove2.me/submissions/1314aba5-ade7-4c1e-9d1a-5e1458f7cffc

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_f8.hex_6b.Thm_Scott1980_Neighborhood_D_trianglelefteq_prod
import Theorems.hex_bd.hex_b5.Thm_Scott1980_Neighborhood_D_trianglelefteq_funSpace
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} (D : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution : D ⊴ prod D D ∧ D ⊴ funSpace D D :=
  ⟨D_trianglelefteq_prod D, D_trianglelefteq_funSpace D⟩
end Scott1980.Neighborhood
