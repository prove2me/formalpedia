-- Prove2me | solution 2 for NRR.EMP.VariableBody.child_body
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:53.785706+00:00
-- url     : https://prove2.me/submissions/be5cc4cc-a5db-4f30-aa2b-5c7b7b7a414c

import Mathlib
import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]
theorem solution
    (z : BodySpace K A × X) (i : Fin n) :
    (child sites hA hn z i).body = canonicalCell sites hA hn z i := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold child; try unfold sites; try unfold body; first | rfl | omega | ring | norm_num | simp_all | grind)
