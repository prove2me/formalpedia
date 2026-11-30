-- Prove2me | solution 1 for Scott1980.Neighborhood.isRetraction_arrowComb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:41:00.543252+00:00
-- url     : https://prove2.me/submissions/42637319-17f3-4e9f-af5e-d2431d949c12

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_0a.hex_77.Thm_Scott1980_Neighborhood_toElementMap_of_comp_eq_idMap
import Theorems.hex_63.hex_ab.Thm_Scott1980_Neighborhood_toElementMap_idem_of_isRetraction
import Theorems.hex_86.hex_e6.Thm_Scott1980_Neighborhood_isRetraction_lamComb
import Theorems.hex_72.hex_70.Thm_Scott1980_Neighborhood_toElementMap_arrowComb
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_d6.hex_2d.Thm_Scott1980_Neighborhood_jArrow_comp_iArrow


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {a b : ApproximableMap U U} (ha : IsRetraction a)
    (hb : IsRetraction b) : IsRetraction (arrowComb a b) := by
  apply ext_of_toElementMap
  intro x
  rw [toElementMap_comp, toElementMap_arrowComb a b ((arrowComb a b).toElementMap x),
    toElementMap_arrowComb a b x, toElementMap_of_comp_eq_idMap jArrow_comp_iArrow,
    toElementMap_idem_of_isRetraction (isRetraction_lamComb ha hb)]
end Scott1980.Neighborhood
