-- Prove2me | solution 3 for TreeStack.RootTask.branch_eq_incident
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:52.718972+00:00
-- url     : https://prove2.me/submissions/29eafcea-1359-4c1e-bc77-a0f532ae8bd2

import Mathlib
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] {T : FiniteTree V}
theorem solution
    {T : FiniteTree V} {C : Configuration V} {r : V}
    (t : RootTask T C r) (h : T.graph.Adj t.1 r) :
    t.branch = incidentBranch T r t.1 h := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold t.branch; try unfold incidentBranch; first | rfl | ring | abel | norm_num | simp_all | grind)
