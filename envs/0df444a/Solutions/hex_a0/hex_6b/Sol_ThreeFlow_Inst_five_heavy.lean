-- Prove2me | solution 1 for ThreeFlow.Inst.five_heavy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:45:49.131934+00:00
-- url     : https://prove2.me/submissions/92d9a6c2-55fc-4d54-bfb5-b3b1e45e792f

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_e4.hex_14.Thm_ThreeFlow_five_heavy_arith
public import Theorems.hex_63.hex_8b.Thm_ThreeFlow_Inst_fine_of_erase
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_bc.hex_f6.Thm_ThreeFlow_cut_card_insert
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
include hR htype hx
namespace ThreeFlow.Inst
theorem _root_.solution {a : V} (ha5 : I.d {a} = 5) {S : Finset V} (hSW : S ⊆ I.W.erase x)
    (haS : a ∈ S) (hS : DangV (I.d S) (I.bs S)) : 3 ≤ ebtw I.M {a} (S.erase a) := by
  have haW : a ∈ I.W := mem_of_mem_erase (hSW haS)
  have hβa : I.β a = 1 := by
    rcases htype a haW with h | h
    · exact h.2
    · omega
  have haR : a ∉ S.erase a := notMem_erase a S
  by_cases hR0 : (S.erase a).Nonempty
  · have hF := fine_of_erase hR htype hx ((erase_subset _ _).trans hSW) hR0
    have hins := cut_card_insert I.M _ haR
    rw [insert_erase haS] at hins
    have hb : I.bs S = 1 + I.bs (S.erase a) := by
      simp only [bs]
      rw [← sum_erase_add _ _ haS, hβa, add_comm]
    simp only [d] at ha5
    rw [ha5] at hins
    exact five_heavy_arith (by simp only [d]; omega) hb hS hF
  · rw [not_nonempty_iff_eq_empty] at hR0
    have : S = {a} := by
      rw [← insert_erase haS, hR0]
      rfl
    rw [this, ha5] at hS
    unfold DangV at hS
    omega
end ThreeFlow.Inst
