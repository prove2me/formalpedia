-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise412.no_greatest_fixedPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:31:20.365491+00:00
-- url     : https://prove2.me/submissions/d0a5e0e3-0355-452a-a977-9f99a9b0b430

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_65.hex_ab.Def_Scott1980_Neighborhood_Exercise412
import Theorems.hex_e0.hex_6c.Thm_Scott1980_Neighborhood_Exercise412_elemOne_not_le_elemZero
import Theorems.hex_57.hex_39.Thm_Scott1980_Neighborhood_Exercise412_elemZero_not_le_elemOne
import Theorems.hex_80.hex_a5.Thm_Scott1980_Neighborhood_Exercise412_idMap_fixed
import Theorems.hex_b5.hex_4e.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_bot_lt_elemZero
import Theorems.hex_9b.hex_0e.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_element_classification


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise412
open NeighborhoodSystem ApproximableMap Example12 Example12.neighborhoodSystem
namespace Scott1980.Neighborhood.Exercise412
theorem _root_.solution :
    ¬ ∃ z : T.Element, (idMap T).toElementMap z = z ∧
      ∀ x, (idMap T).toElementMap x = x → x ≤ z := by
  rintro ⟨z, _, hz⟩
  have h0 : elemZero ≤ z := hz elemZero (idMap_fixed elemZero)
  have h1 : elemOne ≤ z := hz elemOne (idMap_fixed elemOne)
  rcases element_classification z with rfl | rfl | rfl
  · exact (bot_lt_elemZero).2 h0
  · exact elemOne_not_le_elemZero h1
  · exact elemZero_not_le_elemOne h0
end Scott1980.Neighborhood.Exercise412
