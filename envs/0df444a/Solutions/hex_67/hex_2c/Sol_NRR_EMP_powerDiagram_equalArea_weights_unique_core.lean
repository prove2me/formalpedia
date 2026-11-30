-- Prove2me | solution 1 for NRR.EMP.powerDiagram_equalArea_weights_unique_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:52:48.383875+00:00
-- url     : https://prove2.me/submissions/40b2e891-15f5-49d8-a359-78f7e5277998

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Definitions.hex_de.hex_91.Def_NRR_EMP_EqualAreaWeightMaxUnion
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
import Theorems.hex_4d.hex_5d.Thm_NRR_EMP_weightDifference_eq_of_equalArea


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
    (hs : Function.Injective s)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w') :
    ∃ c : ℝ, ∀ i, w' i = w i + c := by
  by_cases hn0 : n = 0
  · subst n
    exact ⟨0, fun i => Fin.elim0 i⟩
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let i0 : Fin n := ⟨0, hn⟩
    refine ⟨w' i0 - w i0, ?_⟩
    intro i
    have hdiff := EMP.weightDifference_eq_of_equalArea K s hn hs hw hw' i i0
    linarith
end EMP
end NRR
