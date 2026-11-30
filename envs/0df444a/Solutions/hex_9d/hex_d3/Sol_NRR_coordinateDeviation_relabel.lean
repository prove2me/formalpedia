-- Prove2me | solution 1 for NRR.coordinateDeviation_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:08:04.58514+00:00
-- url     : https://prove2.me/submissions/322ef725-125d-4e60-a379-5d45ec69fdec

import Definitions.hex_34.hex_d1.Def_NRR_PrimeModel_ZeroSumAlgebra
import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition
import Theorems.hex_bf.hex_67.Thm_NRR_coordinateMean_relabel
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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {n : ℕ}
namespace NRR
theorem _root_.solution
    (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    coordinateDeviation hn (fun i => v (σ.symm i)) =
      ZeroSum.relabel σ (coordinateDeviation hn v) := by
  apply ZeroSum.ext
  intro i
  rw [coordinateDeviation_apply, ZeroSum.relabel_apply,
    coordinateDeviation_apply, coordinateMean_relabel]
end NRR
