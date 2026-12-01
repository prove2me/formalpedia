-- Prove2me | solution 1 for ThreeFlow.Inst.bs_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:42:56.428739+00:00
-- url     : https://prove2.me/submissions/c5be66a0-e527-4b21-a5b6-c7e3cd1c2cce

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive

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
theorem _root_.solution (I : Inst V E) (w : V) : I.bs {w} = I.β w := sum_singleton _ _
end ThreeFlow.Inst
