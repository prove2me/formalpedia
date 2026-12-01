-- Prove2me | solution 1 for ThreeFlow.Inst.contrRoot_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:40.136003+00:00
-- url     : https://prove2.me/submissions/1172cdb7-002c-4b77-9b70-3bc299738177

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.contrRoot_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}
namespace ThreeFlow.Inst
theorem _root_.solution (hAW : A ⊆ I.W) : (I.contrRoot A g).W = A := by
  simp only [W, contrRoot]
  exact erase_insert (z_not_mem_of hAW)
end ThreeFlow.Inst
