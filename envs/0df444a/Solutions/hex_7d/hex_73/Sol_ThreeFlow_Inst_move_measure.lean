-- Prove2me | solution 1 for ThreeFlow.Inst.move_measure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:21:33.758439+00:00
-- url     : https://prove2.me/submissions/90877f8c-0e16-45fc-bdc4-d95ddc2f2f8b

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Theorems.hex_93.hex_bd.Thm_ThreeFlow_Inst_EdgeUV_not_cut_z
public import Theorems.hex_44.hex_2f.Thm_ThreeFlow_Inst_cut_z_moveEnd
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
theorem _root_.solution (h : EdgeUV I e u v) (hdef : Deficient (I.d {I.z}) (I.β I.z)) :
    (I.move e u s).measure < I.measure := by
  have hcz := cut_z_moveEnd h
  have h1 : (I.move e u s).d {(I.move e u s).z} = I.d {I.z} + 1 := by
    change ((moveEnd I.M e u I.z).cut {I.z}).card = _
    rw [hcz, card_insert_of_notMem h.not_cut_z]
    rfl
  have h2 : I.d {I.z} ≤ 5 := by rcases hdef with h | ⟨h, -⟩ <;> omega
  simp only [measure]
  rw [h1]
  change 8 * (I.S.card + I.M.act.card) + (7 - (I.d {I.z} + 1)) < _
  omega
end ThreeFlow.Inst
