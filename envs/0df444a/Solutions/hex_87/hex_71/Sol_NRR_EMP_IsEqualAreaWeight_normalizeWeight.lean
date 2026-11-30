-- Prove2me | solution 1 for NRR.EMP.IsEqualAreaWeight_normalizeWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:25:44.836565+00:00
-- url     : https://prove2.me/submissions/dfaa8af0-bd04-4d82-b11a-64cf36e89b03

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
import Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
import Theorems.hex_cd.hex_de.Thm_NRR_EMP_normalizeWeight_eq_addConstWeight
import Theorems.hex_95.hex_05.Thm_NRR_EMP_areaVec_addConstWeight
import Theorems.hex_77.hex_1c.Thm_NRR_EMP_areaVec_apply
import Theorems.hex_9a.hex_ba.Thm_NRR_PowerDiagram_areaVec_apply
attribute [local simp] NRR.EMP.areaVec_apply
attribute [local simp] NRR.PowerDiagram.areaVec_apply



set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hw : EMP.IsEqualAreaWeight K s w) (hn : 0 < n) :
    EMP.IsEqualAreaWeight K s (EMP.normalizeWeight w) := by
  intro i
  rw [EMP.normalizeWeight_eq_addConstWeight]
  have := congrFun (EMP.areaVec_addConstWeight K s w (-(EMP.weightMean w))) i
  rw [EMP.areaVec_apply] at this ⊢
  rw [this]
  exact hw i
end EMP
end NRR
