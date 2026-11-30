-- Prove2me | solution 1 for Scott1980.Neighborhood.theorem_8_8_b_strong
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:26:52.157138+00:00
-- url     : https://prove2.me/submissions/a5545ccb-ee09-41ba-bcb3-4963e37f441f

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Theorems.hex_68.hex_b7.Thm_Scott1980_Neighborhood_isoProj_comp_isoInj
import Theorems.hex_9f.hex_55.Thm_Scott1980_Neighborhood_isoInj_comp_isoProj
import Theorems.hex_0d.hex_0e.Thm_Scott1980_Neighborhood_isoInj_isComputableMap
import Theorems.hex_f6.hex_46.Thm_Scott1980_Neighborhood_isoProj_isComputableMap
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_81.hex_58.Thm_Domain_Recursive_REPred_proj
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_43.hex_c8.Thm_Scott1980_Neighborhood_ApproximableMap_comp_assoc
import Theorems.hex_a3.hex_14.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_comp
import Theorems.hex_b6.hex_4d.Thm_Scott1980_Neighborhood_DprimeUCode_inj_isComputableMap
import Theorems.hex_2c.hex_80.Thm_Scott1980_Neighborhood_DprimeUCode_proj_isComputableMap
import Theorems.hex_ae.hex_06.Thm_Scott1980_Neighborhood_comp_isComputable


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution :
    ∃ (i : ApproximableMap D U) (j : ApproximableMap U D),
      j.comp i = idMap D ∧ i.comp j ≤ idMap U ∧
        IsComputableMap P UComputablePresentation i ∧
        IsComputableMap UComputablePresentation P j := by
  set h := DprimeUCode_subsystem P with hh
  refine ⟨h.inj.comp (isoInj P), (isoProj P).comp h.proj, ?_, ?_, ?_, ?_⟩
  · rw [comp_assoc, ← comp_assoc h.proj h.inj (isoInj P), h.proj_comp_inj, idMap_comp]
    exact isoProj_comp_isoInj P
  · have heq : (h.inj.comp (isoInj P)).comp ((isoProj P).comp h.proj) = h.inj.comp h.proj := by
      rw [comp_assoc, ← comp_assoc (isoInj P) (isoProj P) h.proj, isoInj_comp_isoProj, idMap_comp]
    rw [heq]
    exact h.inj_comp_proj_le
  · exact comp_isComputable (isoInj_isComputableMap P) (DprimeUCode_inj_isComputableMap P)
  · exact comp_isComputable (DprimeUCode_proj_isComputableMap P) (isoProj_isComputableMap P)
end Scott1980.Neighborhood
