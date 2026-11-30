-- Prove2me | solution 1 for NRR.EMP.VariableBody.cellSet_measurableSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:31:34.778352+00:00
-- url     : https://prove2.me/submissions/7b4afdf0-b663-48aa-ba15-b96c67f1e498

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Theorems.hex_f3.hex_8f.Thm_NRR_EMP_VariableBody_cellSet_isCompact
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_06.hex_96.Thm_NRR_Halfspace_isClosed


set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (cellSet hA C s w i) :=
  (cellSet_isCompact hA C s w i).isClosed.measurableSet
end NRR.EMP.VariableBody
