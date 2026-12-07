-- Prove2me | solution 2 for ThreeFlow.Inst.W_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:45.313996+00:00
-- url     : https://prove2.me/submissions/2f53e872-3c8c-474f-8c22-2237bead0217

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
theorem solution (I : Inst V E) : I.W = I.S.erase I.z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
