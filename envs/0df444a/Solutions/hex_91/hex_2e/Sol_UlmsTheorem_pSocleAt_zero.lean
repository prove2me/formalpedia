-- Prove2me | solution 1 for UlmsTheorem.pSocleAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:55:31.323939+00:00
-- url     : https://prove2.me/submissions/12d00e29-0c9f-4034-a655-37a99cb34694

module
public import Mathlib.Algebra.Module.ZMod
public import Definitions.hex_e5.hex_0a.Def_LeanPool_UlmsTheorem_PGroups_UlmSubgroups
public import Definitions.hex_83.hex_00.Def_LeanPool_UlmsTheorem_PGroups_Socle
public import Theorems.hex_f8.hex_67.Thm_UlmsTheorem_mem_pImage
public import Theorems.hex_5b.hex_90.Thm_UlmsTheorem_mem_ulmSubgroup_add_one_iff
public import Theorems.hex_45.hex_65.Thm_UlmsTheorem_ulmSubgroup_zero
attribute [local simp] UlmsTheorem.mem_pImage
attribute [local simp] UlmsTheorem.mem_ulmSubgroup_add_one_iff
attribute [local simp] UlmsTheorem.ulmSubgroup_zero



set_option autoImplicit true
@[expose] public section
public section
open UlmsTheorem
open Ordinal
variable (p : ℕ)
variable {G : Type*} [AddCommGroup G]
namespace UlmsTheorem
theorem _root_.solution : pSocleAt p (0 : Ordinal) (G := G) = pSocle p := by
  simp [pSocleAt, ulmSubgroup_zero]
end UlmsTheorem
