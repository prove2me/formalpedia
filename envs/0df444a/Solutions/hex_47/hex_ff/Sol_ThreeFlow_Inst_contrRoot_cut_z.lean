-- Prove2me | solution 1 for ThreeFlow.Inst.contrRoot_cut_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:50.549536+00:00
-- url     : https://prove2.me/submissions/91728b8a-9401-45fd-ac58-d09e6a05e161

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_e1.hex_6e.Thm_ThreeFlow_Inst_z_mem_compl
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_c2.hex_03.Thm_ThreeFlow_contrM_cut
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
theorem _root_.solution (hI : I.Pre) (hAW : A ⊆ I.W) :
    (I.contrRoot A g).M.cut {I.z} = I.M.cut (I.S \ A) := by
  simp only [contrRoot]
  rw [contrM_cut I.M (z_mem_compl hI hAW)]
  · have : {I.z} ∪ (I.S \ A) = I.S \ A := by
      rw [union_eq_right, singleton_subset_iff]
      exact z_mem_compl hI hAW
    simp [expand, this]
  · intro v hv _
    exact mem_singleton.mp hv
end ThreeFlow.Inst
