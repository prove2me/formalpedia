-- Prove2me | solution 2 for Scott1980.Neighborhood.toApproxMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:25.129943+00:00
-- url     : https://prove2.me/submissions/179e3d81-fb10-4c9d-9e88-94e987cbf44e

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {a b : (funSpace D E).Element} (h : toApproxMap a = toApproxMap b) :
    a = b := by
  rw [← toFilter_toApproxMap a, ← toFilter_toApproxMap b, h]
end Scott1980.Neighborhood
