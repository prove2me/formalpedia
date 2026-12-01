-- Prove2me | solution 1 for ThreeFlow.Inst.flip_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:33:20.052658+00:00
-- url     : https://prove2.me/submissions/03487b00-1240-43cc-9936-f88f6876c157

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
theorem _root_.solution (e : E) : (I.flip e).M = I.M := rfl
end ThreeFlow.Inst
