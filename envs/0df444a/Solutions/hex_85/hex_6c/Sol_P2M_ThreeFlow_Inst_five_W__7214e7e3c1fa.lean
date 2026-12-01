-- Prove2me | solution 1 for P2M_ThreeFlow_Inst_five_W__7214e7e3c1fa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:43:46.079727+00:00
-- url     : https://prove2.me/submissions/853fa9c7-6e49-4af6-9f27-6c45a9d54afd

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_3d.hex_1c.Thm_ThreeFlow_Inst_other_mem_W
public import Theorems.hex_bc.hex_f6.Thm_ThreeFlow_cut_card_insert
public import Theorems.hex_9e.hex_4d.Thm_ThreeFlow_ebtw_single_eq
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
variable (hI : I.Good) (hR : I.NoTight)
  (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
  {x : V} (hx : x ∈ I.W) (hdx : I.d {x} = 5) (hβx : I.β x = 1)
include hI hx hdx hβx
namespace ThreeFlow.Inst
theorem _root_.solution (hN : (wEdges I x).card = 4) (hdW : I.d I.W = 5) (hbW : I.bs I.W = 1) :
    I.d (I.W.erase x) = 8 ∧ I.bs (I.W.erase x) = 0 := by
  have hxY : x ∉ I.W.erase x := notMem_erase x _
  have hins := cut_card_insert I.M _ hxY
  rw [insert_erase hx] at hins
  have heb : ebtw I.M {x} (I.W.erase x) = 4 := by
    rw [ebtw_single_eq I.M hxY, ← hN]
    congr 1
    ext e
    simp only [wEdges, mem_filter]
    constructor
    · rintro ⟨he, h⟩
      exact ⟨he, (mem_W.mp (mem_of_mem_erase h)).1⟩
    · rintro ⟨he, h⟩
      exact ⟨he, mem_erase.mpr ⟨(ends_other he).2, other_mem_W hI he h⟩⟩
  constructor
  · simp only [d] at hdW hdx ⊢
    omega
  · have : I.bs (I.W.erase x) + I.β x = I.bs I.W := by
      simp only [bs]
      exact sum_erase_add _ _ hx
    rw [hβx, hbW] at this
    linear_combination this
end ThreeFlow.Inst
