-- Prove2me | solution 1 for FFactor.disjoint_Sset_Tset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T06:02:57.074801+00:00
-- url     : https://prove2.me/submissions/8500e098-ead7-4e04-a876-4863c6cd4e1e

module
public import Mathlib
public import Definitions.hex_60.hex_47.Def_FFactorLib_FFactorComp
public import Definitions.hex_e1.hex_1b.Def_FFactorLib_FFactorGadget
public import Definitions.hex_8a.hex_07.Def_FFactorLib_FFactorSuff
public import Theorems.hex_5f.hex_76.Thm_FFactor_gadget_adj_inl_inl
public import Theorems.hex_bb.hex_59.Thm_FFactor_gadget_adj_inl_inr
public import Theorems.hex_aa.hex_65.Thm_FFactor_gadget_adj_inr_inl
public import Theorems.hex_99.hex_0c.Thm_FFactor_gadget_adj_inr_inr
public import Theorems.hex_9c.hex_6d.Thm_FFactor_mem_del_verts
attribute [local simp] FFactor.gadget_adj_inl_inl
attribute [local simp] FFactor.gadget_adj_inl_inr
attribute [local simp] FFactor.gadget_adj_inr_inl
attribute [local simp] FFactor.gadget_adj_inr_inr
attribute [local simp] FFactor.mem_del_verts



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph Classical
open FFactor
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
variable {U : Set (GV G f)}
namespace FFactor
theorem _root_.solution : Disjoint (Sset G f U) (Tset G f U) := by
  rw [Finset.disjoint_left]
  intro v hv
  simp only [Sset, mem_filter, mem_univ, true_and] at hv
  exact hv.1
end FFactor
