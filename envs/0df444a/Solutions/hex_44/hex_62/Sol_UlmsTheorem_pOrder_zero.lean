-- Prove2me | solution 1 for UlmsTheorem.pOrder_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:55:13.232836+00:00
-- url     : https://prove2.me/submissions/e229287c-9622-4577-befa-8d0f8954f78b

module
public import Definitions.hex_12.hex_4b.Def_LeanPool_UlmsTheorem_PGroups_Heights
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.NormNum.GCD
public import Definitions.hex_4a.hex_4e.Def_LeanPool_UlmsTheorem_Ulm_Pure
public import Theorems.hex_f8.hex_67.Thm_UlmsTheorem_mem_pImage
public import Theorems.hex_5b.hex_90.Thm_UlmsTheorem_mem_ulmSubgroup_add_one_iff
public import Theorems.hex_ef.hex_a3.Thm_UlmsTheorem_pHeight_zero
public import Theorems.hex_45.hex_65.Thm_UlmsTheorem_ulmSubgroup_zero
attribute [local simp] UlmsTheorem.mem_pImage
attribute [local simp] UlmsTheorem.mem_ulmSubgroup_add_one_iff
attribute [local simp] UlmsTheorem.pHeight_zero
attribute [local simp] UlmsTheorem.ulmSubgroup_zero



set_option autoImplicit true
@[expose] public section
public section
open UlmsTheorem
open Ordinal
universe u
variable (p : ℕ)
variable {G : Type u} [AddCommGroup G]
variable {H : Type u} [AddCommGroup H]
namespace UlmsTheorem
theorem _root_.solution : pOrder p (0 : G) = 0 :=
  le_antisymm (iInf_le_of_le 0 <| iInf_le_of_le (by simp) le_rfl) bot_le
end UlmsTheorem
