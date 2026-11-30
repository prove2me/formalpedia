-- Prove2me | solution 1 for Scott1980.Neighborhood.isRetraction_prodComb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:38:06.148541+00:00
-- url     : https://prove2.me/submissions/12678f07-e1f8-45c6-8015-1cd52f8a4c68

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_0a.hex_77.Thm_Scott1980_Neighborhood_toElementMap_of_comp_eq_idMap
import Theorems.hex_63.hex_ab.Thm_Scott1980_Neighborhood_toElementMap_idem_of_isRetraction
import Theorems.hex_3d.hex_9a.Thm_Scott1980_Neighborhood_toElementMap_prodComb
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_38.hex_fa.Thm_Scott1980_Neighborhood_jTimes_comp_iTimes


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {a b : ApproximableMap U U} (ha : IsRetraction a)
    (hb : IsRetraction b) : IsRetraction (prodComb a b) := by
  apply ext_of_toElementMap
  intro x
  rw [toElementMap_comp, toElementMap_prodComb a b ((prodComb a b).toElementMap x),
    toElementMap_prodComb a b x, toElementMap_of_comp_eq_idMap jTimes_comp_iTimes, fst_pair,
    snd_pair, toElementMap_idem_of_isRetraction ha, toElementMap_idem_of_isRetraction hb]
end Scott1980.Neighborhood
