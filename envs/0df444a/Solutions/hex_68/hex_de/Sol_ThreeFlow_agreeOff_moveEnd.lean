-- Prove2me | solution 1 for ThreeFlow.agreeOff_moveEnd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:08.462016+00:00
-- url     : https://prove2.me/submissions/9dd5703d-99ad-4512-997f-4342c6d0bca2

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (e : E) (u w : V) : AgreeOff M (moveEnd M e u w) {e} := by
  intro e' he'
  rw [mem_singleton] at he'
  simp [moveEnd, Function.update_of_ne he']
end ThreeFlow
