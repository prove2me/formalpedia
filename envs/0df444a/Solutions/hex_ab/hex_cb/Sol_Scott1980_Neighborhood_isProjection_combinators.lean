-- Prove2me | solution 1 for Scott1980.Neighborhood.isProjection_combinators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:31.209651+00:00
-- url     : https://prove2.me/submissions/6fd30c4b-cd4d-4850-8561-074ad1903adb

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_97.hex_b5.Thm_Scott1980_Neighborhood_isProjection_prodComb
import Theorems.hex_79.hex_bf.Thm_Scott1980_Neighborhood_isProjection_arrowComb
import Theorems.hex_68.hex_56.Thm_Scott1980_Neighborhood_isProjection_sumComb

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {a b : ApproximableMap U U}
    (ha : IsProjection a) (hb : IsProjection b) :
    IsProjection (sumComb a b) ∧ IsProjection (prodComb a b) ∧ IsProjection (arrowComb a b) :=
  ⟨isProjection_sumComb ha hb, isProjection_prodComb ha hb, isProjection_arrowComb ha hb⟩
end Scott1980.Neighborhood
