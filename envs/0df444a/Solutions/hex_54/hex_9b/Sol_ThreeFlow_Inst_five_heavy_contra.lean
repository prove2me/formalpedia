-- Prove2me | solution 1 for ThreeFlow.Inst.five_heavy_contra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:47:03.351956+00:00
-- url     : https://prove2.me/submissions/d1d0dfb9-1b8e-4f95-845a-a58b77369bb0

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Theorems.hex_29.hex_36.Thm_ThreeFlow_Inst_not_mem_of_sub_erase
public import Theorems.hex_a0.hex_6b.Thm_ThreeFlow_Inst_five_heavy
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_ef.hex_2e.Thm_ThreeFlow_ebtw_empty
public import Theorems.hex_80.hex_23.Thm_ThreeFlow_ebtw_sum_le_cut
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
theorem _root_.solution {a : V} (ha5 : I.d {a} = 5) (hax : 1 ≤ ebtw I.M {a} {x})
    {S S' : Finset V} (hSW : S ⊆ I.W.erase x) (hS'W : S' ⊆ I.W.erase x) (haS : a ∈ S)
    (haS' : a ∈ S') (hS : DangV (I.d S) (I.bs S)) (hS' : DangV (I.d S') (I.bs S'))
    (hSS' : S ∩ S' = {a}) : False := by
  have h1 := five_heavy hR htype hx ha5 hSW haS hS
  have h2 := five_heavy hR htype hx ha5 hS'W haS' hS'
  have hax' : a ≠ x := fun h => not_mem_of_sub_erase hSW (h ▸ haS)
  have hxS : ∀ T : Finset V, T ⊆ I.W.erase x → x ∉ T.erase a := fun T hT h =>
    not_mem_of_sub_erase hT (mem_of_mem_erase h)
  have hsum := ebtw_sum_le_cut I.M (X := {a}) (Y1 := {x}) (Y2 := S.erase a)
    (Y3 := S'.erase a) (Y4 := ∅) (disjoint_singleton.mpr hax')
    (disjoint_singleton_left.mpr (notMem_erase a S))
    (disjoint_singleton_left.mpr (notMem_erase a S')) (disjoint_empty_right _)
    (disjoint_singleton_left.mpr (hxS S hSW)) (disjoint_singleton_left.mpr (hxS S' hS'W))
    (disjoint_empty_right _) ?_ (disjoint_empty_right _) (disjoint_empty_right _)
  · rw [ebtw_empty] at hsum
    simp only [d] at ha5
    omega
  · rw [disjoint_left]
    intro w hw hw'
    have : w ∈ S ∩ S' := mem_inter.mpr ⟨mem_of_mem_erase hw, mem_of_mem_erase hw'⟩
    rw [hSS', mem_singleton] at this
    exact ne_of_mem_erase hw this
end ThreeFlow.Inst
