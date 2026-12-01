-- Prove2me | solution 1 for ThreeFlow.Inst.expand_ne_W
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:01.292203+00:00
-- url     : https://prove2.me/submissions/710f485e-65e6-43f4-b590-76501f34b330

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_30.hex_9e.Thm_ThreeFlow_Inst_mem_contrW_W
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
theorem _root_.solution (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ (I.contrW A a).W)
    (hne : B ≠ (I.contrW A a).W) : expand A a B ≠ I.W := by
  intro h
  apply hne
  refine Subset.antisymm hB fun v hv => ?_
  rcases (mem_contrW_W ha hAW).mp hv with rfl | ⟨hvW, hvA⟩
  · by_contra haB
    have : v ∈ expand A v B := h ▸ hAW ha
    simp [expand, haB] at this
  · have : v ∈ expand A a B := h ▸ hvW
    simp only [expand] at this
    split_ifs at this
    · rcases mem_union.mp this with h' | h'
      · exact h'
      · exact absurd h' hvA
    · exact this
end ThreeFlow.Inst
