-- Prove2me | solution 1 for ThreeFlow.Inst.ne_W_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:42:53.9973+00:00
-- url     : https://prove2.me/submissions/150eef68-a899-4d11-b8fd-81f60981628e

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
theorem _root_.solution {x : V} (hx : x ∈ I.W) {Y : Finset V} (hxY : x ∉ Y) : Y ≠ I.W :=
  fun h => hxY (h ▸ hx)
end ThreeFlow.Inst
