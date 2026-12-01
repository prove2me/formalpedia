-- Prove2me | solution 1 for ThreeFlow.Inst.W_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:09:55.926808+00:00
-- url     : https://prove2.me/submissions/193bac7a-cd3b-46a2-b0ae-d69647066555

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
theorem _root_.solution (I : Inst V E) : I.W = I.S.erase I.z := rfl
end ThreeFlow.Inst
