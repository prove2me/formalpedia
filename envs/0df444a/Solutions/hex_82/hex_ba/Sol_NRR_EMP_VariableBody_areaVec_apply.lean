-- Prove2me | solution 1 for NRR.EMP.VariableBody.areaVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:32:16.378273+00:00
-- url     : https://prove2.me/submissions/216a9bc8-9a80-452e-bde5-d1b3a702de44

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    areaVec hA C s w i = cellArea hA C s w i :=
  rfl
end NRR.EMP.VariableBody
