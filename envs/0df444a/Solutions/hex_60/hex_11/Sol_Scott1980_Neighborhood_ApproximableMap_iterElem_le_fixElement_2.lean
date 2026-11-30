-- Prove2me | solution 2 for Scott1980.Neighborhood.ApproximableMap.iterElem_le_fixElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:49:04.112139+00:00
-- url     : https://prove2.me/submissions/d8eaa9ac-02af-4ca9-9441-009f3f7f5a1c

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Definitions.hex_43.hex_28.Def_Scott1980_Neighborhood_Exercise411

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) (n : ℕ) :
    f.iterElem n ≤ f.fixElement :=
  fun _ hX => ⟨n, (mem_iterElem f n).mp hX⟩
end Scott1980.Neighborhood.ApproximableMap
