-- Prove2me | solution 1 for ThreeFlow.Inst.flip_D
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:33:47.539182+00:00
-- url     : https://prove2.me/submissions/72833ecc-7d29-4942-8b84-0d0b42faec1c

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
theorem _root_.solution (e : E) : (I.flip e).D = Function.update I.D e (-I.D e) := rfl
end ThreeFlow.Inst
