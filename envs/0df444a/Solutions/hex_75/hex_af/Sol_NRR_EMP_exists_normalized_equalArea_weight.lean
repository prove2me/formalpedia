-- Prove2me | solution 1 for NRR.EMP.exists_normalized_equalArea_weight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:26:53.433445+00:00
-- url     : https://prove2.me/submissions/cc637bf2-f370-4e47-88b2-3c3e4c819680

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
import Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
import Theorems.hex_87.hex_71.Thm_NRR_EMP_IsEqualAreaWeight_normalizeWeight
import Theorems.hex_31.hex_66.Thm_NRR_EMP_WeightNormalized_normalizeWeight
import Theorems.hex_59.hex_e8.Thm_NRR_EMP_exists_equalArea_weights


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
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    Nonempty (EMP.NormalizedEqualAreaWeight K s) := by
  obtain ⟨w, hw⟩ := EMP.exists_equalArea_weights K s hn hs
  exact ⟨⟨EMP.normalizeWeight w,
    EMP.IsEqualAreaWeight_normalizeWeight K s w hw hn,
    EMP.WeightNormalized_normalizeWeight w hn⟩⟩
end EMP
end NRR
