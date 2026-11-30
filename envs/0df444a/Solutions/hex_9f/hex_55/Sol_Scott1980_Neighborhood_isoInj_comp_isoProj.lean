-- Prove2me | solution 1 for Scott1980.Neighborhood.isoInj_comp_isoProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:23:30.909179+00:00
-- url     : https://prove2.me/submissions/558c3137-1e9c-4fc1-b273-0eb0cefb3a4d

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_0b.hex_7c.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofIso
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution : (isoInj P).comp (isoProj P) = idMap (DprimeUCode P) := by
  apply ext_of_toElementMap
  intro y
  rw [toElementMap_comp]
  show (isoInj P).toElementMap ((isoProj P).toElementMap y) = _
  rw [isoInj, isoProj, toElementMap_ofIso, toElementMap_ofIso, OrderIso.apply_symm_apply,
    toElementMap_idMap]
end Scott1980.Neighborhood
