-- Prove2me | solution 2 for VerifiedHAMT.Map.toRaw_insert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:32.516064+00:00
-- url     : https://prove2.me/submissions/485a84b1-f0cd-462a-a4e4-5e803fe00c31

module
public import Definitions.hex_d5.hex_9f.Def_VerifiedHAMT_InsertProofs
public import Definitions.hex_07.hex_f5.Def_VerifiedHAMT_ContainsThenInsert
public import Definitions.hex_bf.hex_53.Def_VerifiedHAMT_Find
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Batteries.Tactic.Alias
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Map
variable {α : Type u} {β : Type v} [BEq α] [Hashable α]
theorem solution [LawfulBEq α] (map : Map α β) (key : α) (value : β) :
    (map.insert key value).toRaw = VerifiedHAMT.insert map.toRaw key value := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
