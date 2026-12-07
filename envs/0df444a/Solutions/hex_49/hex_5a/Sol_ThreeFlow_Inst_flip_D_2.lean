-- Prove2me | solution 2 for ThreeFlow.Inst.flip_D
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:53.700726+00:00
-- url     : https://prove2.me/submissions/6d89670c-efa6-4fbe-9dd1-572e88055027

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
