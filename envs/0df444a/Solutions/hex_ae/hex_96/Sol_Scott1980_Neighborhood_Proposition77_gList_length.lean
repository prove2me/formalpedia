-- Prove2me | solution 1 for Scott1980.Neighborhood.Proposition77.gList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:56:31.9737+00:00
-- url     : https://prove2.me/submissions/e0425360-2d51-438a-bce2-41849dfff029

import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood.Proposition77
theorem _root_.solution (step : ℕ → ℕ) (w : ℕ) : (gList step w).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [gList, List.length_cons, ih]
end Scott1980.Neighborhood.Proposition77
