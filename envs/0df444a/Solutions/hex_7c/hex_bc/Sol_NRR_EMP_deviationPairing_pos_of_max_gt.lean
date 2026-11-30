-- Prove2me | solution 1 for NRR.EMP.deviationPairing_pos_of_max_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:17.906757+00:00
-- url     : https://prove2.me/submissions/675211b7-cade-4016-a06e-763fa84ec9ac

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Theorems.hex_93.hex_18.Thm_NRR_EMP_deviationPairing_lower_bound_of_max
import Theorems.hex_f7.hex_59.Thm_NRR_SolidConvexBody_area_pos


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
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : Fin n → Real) (hw : EMP.WeightNormalized w)
    (k : Fin n) (hk : ∀ i, w i ≤ w k)
    (hlarge : powerGapBound K s < w k) :
    0 < deviationPairing K s w := by
  have hK : 0 < K.area :=
    (NRR.SolidConvexBody.ofConvexBody K).area_pos
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlarge) hK)
    (deviationPairing_lower_bound_of_max K s hn hs w hw k hk)
end NRR.EMP
