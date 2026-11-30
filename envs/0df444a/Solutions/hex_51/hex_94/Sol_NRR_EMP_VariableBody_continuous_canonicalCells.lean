-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_canonicalCells
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:49:00.984004+00:00
-- url     : https://prove2.me/submissions/c409efcb-debb-480b-b132-9c44a7fa0905

import Definitions.hex_b3.hex_89.Def_NRR_EMP_VariableBody_CanonicalCellGraph
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Theorems.hex_4e.hex_94.Thm_NRR_EMP_VariableBody_continuous_canonicalCell

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n) :
    Continuous fun z : BodySpace K A × X =>
      fun i => canonicalCell sites hA hn z i :=
  continuous_pi (fun i => continuous_canonicalCell sites hA hn i)
end NRR.EMP.VariableBody
