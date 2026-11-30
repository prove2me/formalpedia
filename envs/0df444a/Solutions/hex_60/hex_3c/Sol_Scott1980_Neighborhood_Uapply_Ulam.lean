-- Prove2me | solution 1 for Scott1980.Neighborhood.Uapply_Ulam
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:26:44.776245+00:00
-- url     : https://prove2.me/submissions/7043a0ee-3d7c-4aef-b338-bc07be18e3b1

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem solution (f : ApproximableMap U U) (x : U.Element) :
    Uapply (Ulam f) x = f.toElementMap x := by
  unfold Uapply Ulam
  rw [← toElementMap_comp, jArrow_comp_iArrow, toElementMap_idMap, evalMap_apply]
  change (funSpaceEquiv U U ((funSpaceEquiv U U).symm f)).toElementMap x = f.toElementMap x
  rw [(funSpaceEquiv U U).apply_symm_apply]
