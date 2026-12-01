-- Prove2me | solution 1 for ThreeFlow.Inst.contrRoot_cut_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:51.381103+00:00
-- url     : https://prove2.me/submissions/f343913c-bd7a-471f-bb8a-c1e3bf26c094

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_e1.hex_6e.Thm_ThreeFlow_Inst_z_mem_compl
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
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
theorem _root_.solution (hI : I.Pre) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ A) :
    (I.contrRoot A g).M.cut B = I.M.cut B := by
  simp only [contrRoot]
  rw [contrM_cut I.M (z_mem_compl hI hAW)]
  · have : I.z ∉ B := fun h => z_not_mem_of hAW (hB h)
    simp [expand, this]
  · intro v hv hvC
    exact absurd (hB hv) (mem_sdiff.mp hvC).2
end ThreeFlow.Inst
