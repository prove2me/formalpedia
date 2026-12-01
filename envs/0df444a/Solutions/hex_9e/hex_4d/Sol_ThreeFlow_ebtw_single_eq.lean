-- Prove2me | solution 1 for ThreeFlow.ebtw_single_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:39:03.888184+00:00
-- url     : https://prove2.me/submissions/545b81ab-f8c3-4e5d-b46e-59d6602d9495

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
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
theorem _root_.solution (M : MG V E) {x : V} {Y : Finset V} (hxY : x ∉ Y) :
    ebtw M {x} Y = ((M.cut {x}).filter fun e => other M x e ∈ Y).card := by
  unfold ebtw
  congr 1
  ext e
  rw [mem_filter, mem_filter, MG.mem_cut]
  simp only [mem_singleton]
  constructor
  · rintro ⟨he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨⟨he, Or.inl ⟨h1, fun h => hxY (h ▸ h2)⟩⟩, ?_⟩
      unfold other
      rw [if_pos h1]
      exact h2
    · have : M.src e ≠ x := fun h => hxY (h ▸ h1)
      refine ⟨⟨he, Or.inr ⟨this, h2⟩⟩, ?_⟩
      unfold other
      rw [if_neg this]
      exact h1
  · rintro ⟨⟨he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, h3⟩
    · unfold other at h3
      rw [if_pos h1] at h3
      exact ⟨he, Or.inl ⟨h1, h3⟩⟩
    · unfold other at h3
      rw [if_neg h1] at h3
      exact ⟨he, Or.inr ⟨h3, h2⟩⟩
end ThreeFlow
