-- Prove2me | solution 3 for ThreeFlow.Inst.flip_D
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:05.159866+00:00
-- url     : https://prove2.me/submissions/8c9b32ab-964f-4a51-84a8-4394140e2d8e

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
theorem solution (e : E) : (I.flip e).D = Function.update I.D e (-I.D e) := by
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
  | (try unfold I.flip; try unfold Function.update; try unfold I.D; first | rfl | ring | abel | norm_num | simp_all | grind)
