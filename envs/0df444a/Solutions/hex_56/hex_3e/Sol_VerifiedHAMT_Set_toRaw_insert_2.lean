-- Prove2me | solution 2 for VerifiedHAMT.Set.toRaw_insert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:25.506729+00:00
-- url     : https://prove2.me/submissions/3afd89a1-3087-49e2-959e-efd099348a5d

module
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Lean.Data.PersistentHashSet
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Lean.Data.PersistentHashSet
import all Lean.Data.PersistentHashSet
public import Definitions.hex_ba.hex_f8.Def_VerifiedHAMT_Set
public import Theorems.hex_59.hex_3c.Thm_VerifiedHAMT_Map_toRaw_insert

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Set
variable {α : Type u} [BEq α] [Hashable α]
theorem solution [LawfulBEq α] (set : Set α) (key : α) :
    (set.insert key).toRaw = ⟨VerifiedHAMT.insert set.toMap.toRaw key ()⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
