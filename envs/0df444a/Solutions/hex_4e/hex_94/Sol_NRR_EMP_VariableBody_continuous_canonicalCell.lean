-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_canonicalCell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:48:05.10794+00:00
-- url     : https://prove2.me/submissions/23838ed2-a63a-4a39-bd04-d71a2be8570d

import Definitions.hex_b3.hex_89.Def_NRR_EMP_VariableBody_CanonicalCellGraph
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Theorems.hex_af.hex_61.Thm_NRR_EMP_VariableBody_isClosed_canonicalCellGraph
import Theorems.hex_36.hex_77.Thm_NRR_EMP_VariableBody_continuous_of_isClosed_graph_of_compact


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (i : Fin n) :
    Continuous fun z : BodySpace K A × X =>
      canonicalCell sites hA hn z i :=
  continuous_of_isClosed_graph_of_compact _ (isClosed_canonicalCellGraph sites hA hn i)
end NRR.EMP.VariableBody
