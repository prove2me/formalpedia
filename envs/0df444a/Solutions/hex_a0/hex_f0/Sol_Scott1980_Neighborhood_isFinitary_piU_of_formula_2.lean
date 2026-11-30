-- Prove2me | solution 2 for Scott1980.Neighborhood.isFinitary_piU_of_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:08:50.130623+00:00
-- url     : https://prove2.me/submissions/0b541a34-add7-40d9-a577-58f94e242826

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_15.hex_97.Thm_Scott1980_Neighborhood_isFinitary_piU_of_isFinitary_piD
import Theorems.hex_e3.hex_e2.Thm_Scott1980_Neighborhood_isFinitaryProjection_piD_of_formula

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution {d : ApproximableMap U U}
    (hii : ∀ (x : (funSpace U U).Element) {Y}, ((piD d).toElementMap x).mem Y ↔
      (funSpace U U).mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X) :
    IsFinitary (piU d) :=
  isFinitary_piU_of_isFinitary_piD (isFinitaryProjection_piD_of_formula d hii).2
end Scott1980.Neighborhood
