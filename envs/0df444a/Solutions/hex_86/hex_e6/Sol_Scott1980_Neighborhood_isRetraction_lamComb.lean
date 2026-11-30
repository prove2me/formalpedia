-- Prove2me | solution 1 for Scott1980.Neighborhood.isRetraction_lamComb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:40:10.542227+00:00
-- url     : https://prove2.me/submissions/392a1e7d-95a6-4d76-acc8-9382aca7e7f4

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_7c.hex_f2.Thm_Scott1980_Neighborhood_toApproxMap_toElementMap_lamComb
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_43.hex_c8.Thm_Scott1980_Neighborhood_ApproximableMap_comp_assoc
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {a b : ApproximableMap U U} (ha : IsRetraction a)
    (hb : IsRetraction b) : IsRetraction (lamComb a b) := by
  apply ext_of_toElementMap
  intro φ
  apply (funSpaceEquiv U U).injective
  rw [funSpaceEquiv_apply, funSpaceEquiv_apply, toElementMap_comp,
    toApproxMap_toElementMap_lamComb a b ((lamComb a b).toElementMap φ),
    toApproxMap_toElementMap_lamComb a b φ,
    comp_assoc b ((toApproxMap φ).comp a) a,
    ← comp_assoc b b (((toApproxMap φ).comp a).comp a), hb,
    comp_assoc (toApproxMap φ) a a, ha]
end Scott1980.Neighborhood
