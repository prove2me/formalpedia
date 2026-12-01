-- Prove2me | solution 1 for ThreeFlow.Inst.contrW_cut_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:50.071937+00:00
-- url     : https://prove2.me/submissions/04c60c4b-80b2-4084-a0a5-2428882c784b

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_c2.hex_03.Thm_ThreeFlow_contrM_cut
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W

attribute [local simp] ThreeFlow.Inst.contrW_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}
namespace ThreeFlow.Inst
theorem _root_.solution (ha : a ∈ A) (hAW : A ⊆ I.W) :
    (I.contrW A a).M.cut {I.z} = I.M.cut {I.z} := by
  have hz := z_not_mem_of hAW
  have haz : a ≠ I.z := (mem_W.mp (hAW ha)).1
  simp only [contrW]
  rw [contrM_cut I.M ha]
  · simp [expand, haz]
  · intro v hv hvA
    rw [mem_singleton] at hv
    exact absurd (hv ▸ hvA) hz
end ThreeFlow.Inst
