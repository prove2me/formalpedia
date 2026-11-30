-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise508.Selem_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:29:19.830802+00:00
-- url     : https://prove2.me/submissions/7fddc262-7f7e-4359-994e-bfdf986f606e

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8a.hex_86.Def_Scott1980_Neighborhood_Exercise508
import Theorems.hex_d4.hex_89.Thm_Scott1980_Neighborhood_Exercise508_toApproxMap_toFilter
import Theorems.hex_7d.hex_38.Thm_Scott1980_Neighborhood_Exercise508_Smap_apply

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise508
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {αx αa αb : Type*}
  {Vx : NeighborhoodSystem αx} {Va : NeighborhoodSystem αa} {Vb : NeighborhoodSystem αb}
namespace Scott1980.Neighborhood.Exercise508
theorem _root_.solution (X A B : Dom)
    (F : (X.arrow (A.arrow B)).sys.Element) (G : (X.arrow A).sys.Element) (x : X.sys.Element) :
    (toApproxMap ((toApproxMap ((toApproxMap (Selem X A B)).toElementMap F)).toElementMap G)).toElementMap x
      = (toApproxMap ((toApproxMap F).toElementMap x)).toElementMap ((toApproxMap G).toElementMap x) := by
  rw [Selem, toApproxMap_toFilter]
  exact Smap_apply F G x
end Scott1980.Neighborhood.Exercise508
