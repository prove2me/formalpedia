-- Prove2me | solution 1 for VerifiedHAMT.findD_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T07:57:12.158822+00:00
-- url     : https://prove2.me/submissions/b9f1d2b0-7bc8-45d1-8553-b36d216d121c

module
public import Definitions.hex_8c.hex_f6.Def_VerifiedHAMT_Contains
public import Definitions.hex_d5.hex_9f.Def_VerifiedHAMT_InsertProofs
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Batteries.Tactic.Alias
public import Definitions.hex_bf.hex_53.Def_VerifiedHAMT_Find
public import Theorems.hex_af.hex_f3.Thm_P2M_VerifiedHAMT_find__empty_a79d102e4768
public import Theorems.hex_d5.hex_75.Thm_P2M_VerifiedHAMT_find__insert_4955d8018b2a
public import Theorems.hex_21.hex_25.Thm_P2M_VerifiedHAMT_find__insert_self_b1de16f2743e
public import Theorems.hex_51.hex_53.Thm_VerifiedHAMT_findD_empty
attribute [local simp] VerifiedHAMT.find?_empty
attribute [local simp] VerifiedHAMT.find?_insert
attribute [local simp] VerifiedHAMT.find?_insert_self
attribute [local simp] VerifiedHAMT.findD_empty

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open Lean.PersistentHashMap
variable {α : Type u} {β : Type v}
namespace VerifiedHAMT
theorem _root_.solution [BEq α] [LawfulBEq α] [Hashable α]
    (map : Lean.PersistentHashMap α β) (wf : Valid map) (hu : Unique map.root)
    (key q : α) (value fallback : β) :
    findD (VerifiedHAMT.insert map key value) q fallback =
      if q == key then value else findD map q fallback := by
  simp only [findD, find?_insert map wf hu]
  split <;> rfl
end VerifiedHAMT
