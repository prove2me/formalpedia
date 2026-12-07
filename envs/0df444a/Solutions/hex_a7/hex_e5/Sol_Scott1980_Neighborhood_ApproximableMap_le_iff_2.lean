-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.le_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:15.94112+00:00
-- url     : https://prove2.me/submissions/8f59234e-383d-4328-be42-8bf4ef8289be

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
theorem solution {f g : ApproximableMap V₀ V₁} :
    f ≤ g ↔ ∀ X Y, f.rel X Y → g.rel X Y := by 
  first | exact Iff.rfl | rfl | simp
