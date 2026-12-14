-- Prove2me | solution 2 for TreeStack.OrientedBranch.OccupiedChild.child_vertex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:53.090672+00:00
-- url     : https://prove2.me/submissions/11a4645f-0bae-446f-aca8-ed98f68e5f90

import Mathlib
import Definitions.hex_dc.hex_4c.Def_TreeStack_PebblingMove
import Definitions.hex_d4.hex_8e.Def_TreeStack_Message
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
open TreeStack.OrientedBranch
variable {V : Type*} [Fintype V] {T : FiniteTree V}
variable [DecidableEq V]
theorem solution
    {B : OrientedBranch T} {C : Configuration V}
    (t : B.OccupiedChild C) :
    t.child.vertex = t.1 := by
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
  | (try unfold t.child.vertex; first | rfl | ring | abel | norm_num | simp_all | grind)
