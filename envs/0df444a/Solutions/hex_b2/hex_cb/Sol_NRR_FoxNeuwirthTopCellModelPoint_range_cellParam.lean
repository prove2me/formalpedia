-- Prove2me | solution 1 for NRR.FoxNeuwirthTopCellModelPoint.range_cellParam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:32:48.149413+00:00
-- url     : https://prove2.me/submissions/739588b9-a33c-43cf-9392-86a8b702ffd2

import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_e9.hex_14.Thm_NRR_EMP_VariableBody_WeightBox_ext
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_54.hex_83.Thm_NRR_NiceMV_ext
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.EMP.VariableBody.WeightBox.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] NRR.NiceMV.ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ}
open NRR.FoxNeuwirthTopCellModelPoint
namespace NRR.FoxNeuwirthTopCellModelPoint
theorem _root_.solution (c : FoxNeuwirthTopCell p) :
    Set.range (cellParam c) = cellCarrier c := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro hz
    exact ⟨z.2, by
      apply Prod.ext
      · exact hz.symm
      · rfl⟩
end NRR.FoxNeuwirthTopCellModelPoint
