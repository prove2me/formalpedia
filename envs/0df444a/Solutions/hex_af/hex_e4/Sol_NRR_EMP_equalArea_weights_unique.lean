-- Prove2me | solution 1 for NRR.EMP.equalArea_weights_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:00:36.233331+00:00
-- url     : https://prove2.me/submissions/c4ca3ae8-32e6-4052-9635-90276e604b77

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Definitions.hex_de.hex_91.Def_NRR_EMP_EqualAreaWeightMaxUnion
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
import Theorems.hex_67.hex_2c.Thm_NRR_EMP_powerDiagram_equalArea_weights_unique_core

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
    (hn : 0 < n) (hs : Function.Injective s)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w') :
    ∃ c : ℝ, ∀ i, w' i = w i + c :=
  EMP.powerDiagram_equalArea_weights_unique_core K s hs hw hw'
end EMP
end NRR
