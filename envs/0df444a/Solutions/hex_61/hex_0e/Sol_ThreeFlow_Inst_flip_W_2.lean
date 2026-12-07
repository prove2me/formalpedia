-- Prove2me | solution 2 for ThreeFlow.Inst.flip_W
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:26.151987+00:00
-- url     : https://prove2.me/submissions/651e8cf6-a847-45e4-a8e2-ed6a6aeb7731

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
theorem solution (e : E) : (I.flip e).W = I.W := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
