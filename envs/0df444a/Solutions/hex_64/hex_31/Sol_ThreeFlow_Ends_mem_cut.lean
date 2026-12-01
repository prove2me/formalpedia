-- Prove2me | solution 1 for ThreeFlow.Ends.mem_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:29:42.799274+00:00
-- url     : https://prove2.me/submissions/a6ad0d75-a9ca-4eb8-9690-739154d832e0

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_37.hex_36.Thm_ThreeFlow_Ends_crosses_iff
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses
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
variable {M : MG V E} {e : E} {a b x y : V}
namespace ThreeFlow
namespace Ends
theorem _root_.solution (h : Ends M e a b) (hab : a ≠ b) : e ∈ M.cut {a} := by
  rw [mem_cut_iff_crosses, h.crosses_iff]
  simp [Ne.symm hab]
end Ends
end ThreeFlow
