-- Prove2me | solution 1 for NRR.EMP.VariableBody.child_subset_parent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:47:21.609887+00:00
-- url     : https://prove2.me/submissions/52d10bf1-4cbc-4cf0-8f63-91114c20edd5

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
import Theorems.hex_f1.hex_db.Thm_NRR_ConvexSubbody_subset_parent


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (z : BodySpace K A × X) (i : Fin n) :
    ((child sites hA hn z i).body : Set Plane) ⊆ (K : Set Plane) :=
  (canonicalCell sites hA hn z i).subset_parent
end NRR.EMP.VariableBody
