-- Prove2me | solution 1 for Scott1980.Neighborhood.sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:37:37.314236+00:00
-- url     : https://prove2.me/submissions/35fc017f-2634-4bf4-be8f-bf31ed574930

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution (f : ApproximableMap E E) : sub f ≤ f := by
  rintro X Z hr
  obtain ⟨hX, hZ, Y, ⟨hYE, hYf⟩, hXY, hYZ⟩ := sub_rel.mp hr
  have h1 : f.rel X Y := f.mono hYf hXY subset_rfl hX hYE
  exact f.mono h1 subset_rfl hYZ hX hZ
end Scott1980.Neighborhood
