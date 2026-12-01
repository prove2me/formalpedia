-- Prove2me | solution 1 for ThreeFlow.Inst.cut_z_moveEnd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:20:38.416127+00:00
-- url     : https://prove2.me/submissions/64a882e3-6a79-42ee-a4d6-70036121cbd2

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_46.hex_a1.Thm_P2M_ThreeFlow_Inst_EdgeUV_mem_cut_z__7d48234ebda4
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
theorem _root_.solution (h : EdgeUV I e u v) :
    (moveEnd I.M e u I.z).cut {I.z} = insert e (I.M.cut {I.z}) := by
  ext e'
  by_cases he' : e' = e
  · subst he'
    simp [h.mem_cut_z']
  · rw [mem_insert, or_iff_right he', MG.mem_cut, MG.mem_cut]
    simp [moveEnd, Function.update_of_ne he']
end ThreeFlow.Inst
