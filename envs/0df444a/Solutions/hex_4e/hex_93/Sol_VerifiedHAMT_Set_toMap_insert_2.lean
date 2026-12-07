-- Prove2me | solution 2 for VerifiedHAMT.Set.toMap_insert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:02.443144+00:00
-- url     : https://prove2.me/submissions/a820c83f-c119-4296-b787-7783173246b1

module
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Lean.Data.PersistentHashSet
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Lean.Data.PersistentHashSet
import all Lean.Data.PersistentHashSet
public import Definitions.hex_ba.hex_f8.Def_VerifiedHAMT_Set
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Set
variable {α : Type u} [BEq α] [Hashable α]
theorem solution [LawfulBEq α] (set : Set α) (key : α) :
    (set.insert key).toMap = set.toMap.insert key () := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
