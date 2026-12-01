-- Prove2me | solution 1 for ThreeFlow.Inst.flip_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:45.850358+00:00
-- url     : https://prove2.me/submissions/1dc0f7f5-4be4-4ed3-9f7d-544078f37815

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
namespace ThreeFlow.Inst
theorem _root_.solution (e : E) : (I.flip e).W = I.W := rfl
end ThreeFlow.Inst
