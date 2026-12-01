-- Prove2me | solution 1 for P2M_ThreeFlow_Inst_EdgeUV_mem_cut_z__7d48234ebda4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:19:52.597753+00:00
-- url     : https://prove2.me/submissions/55b29b63-0e06-4059-a99a-afda25545905

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_06.hex_68.Thm_ThreeFlow_Inst_EdgeUV_move_ends
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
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
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}
namespace ThreeFlow.Inst
namespace EdgeUV
theorem _root_.solution (h : EdgeUV I e u v) : e ∈ (moveEnd I.M e u I.z).cut {I.z} := by
  rw [MG.mem_cut]
  refine ⟨h.act, ?_⟩
  rcases h.move_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h3, h4, h.hv]
end EdgeUV
end ThreeFlow.Inst
