-- Prove2me | solution 1 for NRR.EMP.norm_site_le_finiteSiteRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:50:47.096466+00:00
-- url     : https://prove2.me/submissions/f48e5d5b-c617-4e47-8a43-37a2f66b61a4

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry MeasureTheory
open NRR
open NRR.EMP
variable {n : Nat}
namespace NRR.EMP
theorem _root_.solution (s : Fin n → Plane) (i : Fin n) :
    ‖s i‖ ≤ finiteSiteRadius s := by
  unfold finiteSiteRadius
  exact Finset.single_le_sum (fun j _ => norm_nonneg (s j)) (Finset.mem_univ i)
end NRR.EMP
