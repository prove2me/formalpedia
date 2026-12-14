-- Prove2me | solution 2 for TreeStack.OrientedBranch.childBranch_root
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:39.884213+00:00
-- url     : https://prove2.me/submissions/b295bdaa-8476-4de1-b9ee-e25be521664c

import Mathlib
import Definitions.hex_5c.hex_a5.Def_TreeStack_Basic
import Definitions.hex_f0.hex_30.Def_TreeStack_Branch
set_option autoImplicit false
open TreeStack
open TreeStack.OrientedBranch
variable {V : Type*} [Fintype V] {T : FiniteTree V}
theorem solution (B : OrientedBranch T) (c : B.Child) :
    (B.childBranch c).root = c.vertex := by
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
  | (try unfold B.childBranch; try unfold root; try unfold c.vertex; first | rfl | ring | abel | norm_num | simp_all | grind)
