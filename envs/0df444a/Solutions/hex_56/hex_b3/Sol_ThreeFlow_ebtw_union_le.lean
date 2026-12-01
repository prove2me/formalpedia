-- Prove2me | solution 1 for ThreeFlow.ebtw_union_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:03.750152+00:00
-- url     : https://prove2.me/submissions/9fb6741c-8716-409b-ac11-920744feabd6

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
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
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (X Y Z : Finset V) :
    ebtw M (X ∪ Y) Z ≤ ebtw M X Z + ebtw M Y Z := by
  unfold ebtw
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro e he
  simp only [mem_filter, mem_union] at he ⊢
  tauto
end ThreeFlow
