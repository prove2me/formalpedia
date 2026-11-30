-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitary_piU_of_formula
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:13.075545+00:00
-- url     : https://prove2.me/submissions/0bddbd03-008d-48d7-9c79-5b4ee4eb61dc

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_15.hex_97.Thm_Scott1980_Neighborhood_isFinitary_piU_of_isFinitary_piD
import Theorems.hex_61.hex_b0.Thm_Scott1980_Neighborhood_isFinitaryProjection_piD
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem solution {d : ApproximableMap U U}
    (hii : ∀ (x : (funSpace U U).Element) {Y}, ((piD d).toElementMap x).mem Y ↔
      (funSpace U U).mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X) :
    IsFinitary (piU d) := by
  have _ := hii
  exact isFinitary_piU_of_isFinitary_piD (isFinitaryProjection_piD d).2
