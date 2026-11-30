-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_areaVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:38:20.264993+00:00
-- url     : https://prove2.me/submissions/09e5f916-4747-429b-8dc3-f0c53713edf0

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Theorems.hex_80.hex_bc.Thm_NRR_EMP_VariableBody_continuous_cellArea


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (hA : 0 < A) :
    Continuous fun z :
        BodySpace K A × Config n × (Fin n → ℝ) =>
      areaVec hA z.1 z.2.1 z.2.2 := by
  refine continuous_pi (fun i => ?_)
  exact continuous_cellArea hA i
end NRR.EMP.VariableBody
