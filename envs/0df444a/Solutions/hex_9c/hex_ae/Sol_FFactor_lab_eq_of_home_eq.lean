-- Prove2me | solution 1 for FFactor.lab_eq_of_home_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T06:00:55.376795+00:00
-- url     : https://prove2.me/submissions/24c19db1-7ad8-4b50-9044-2ad77258b62b

module
public import Mathlib
public import Definitions.hex_60.hex_47.Def_FFactorLib_FFactorComp
public import Definitions.hex_e1.hex_1b.Def_FFactorLib_FFactorGadget
public import Definitions.hex_8a.hex_07.Def_FFactorLib_FFactorSuff
public import Theorems.hex_4c.hex_ea.Thm_FFactor_home_inl
public import Theorems.hex_44.hex_51.Thm_FFactor_home_inr
public import Theorems.hex_f3.hex_09.Thm_FFactor_lab_of_notMem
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


attribute [local simp] FFactor.home_inl
attribute [local simp] FFactor.home_inr

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph Classical
open FFactor
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
variable [DecidableEq V] {U : Set (GV G f)}
namespace FFactor
theorem _root_.solution {a b : GV G f} (hab : home G f U a = home G f U b)
    (h : home G f U a ∉ Sset G f U ∪ Tset G f U) : lab G f U a = lab G f U b := by
  rw [lab_of_notMem h, lab_of_notMem (hab ▸ h)]
  congr 2
  exact Subtype.ext hab
end FFactor
