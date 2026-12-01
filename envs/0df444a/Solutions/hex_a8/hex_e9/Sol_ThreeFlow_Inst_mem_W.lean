-- Prove2me | solution 1 for ThreeFlow.Inst.mem_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:08:30.20013+00:00
-- url     : https://prove2.me/submissions/9a4b963e-3573-41f3-945f-fee1bee50cee

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} {v : V} : v ∈ I.W ↔ v ≠ I.z ∧ v ∈ I.S := mem_erase
end ThreeFlow.Inst
