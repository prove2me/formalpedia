-- Prove2me | solution 2 for TreeStack.RootTask.branch_parent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:52.918042+00:00
-- url     : https://prove2.me/submissions/f1e461ba-b57a-49b7-967c-71a1da5176e9

import Mathlib
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] {T : FiniteTree V}
theorem solution
    {T : FiniteTree V} {C : Configuration V} {r : V}
    (t : RootTask T C r) :
    t.branch.parent = r := by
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
  | (try unfold t.branch.parent; first | rfl | ring | abel | norm_num | simp_all | grind)
