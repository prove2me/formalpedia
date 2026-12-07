-- Prove2me | solution 2 for VerifiedHAMT.Set.toRaw_ofRaw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:55.741395+00:00
-- url     : https://prove2.me/submissions/a65aa877-0f75-43fa-a86a-8de722e486a1

module
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Lean.Data.PersistentHashSet
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Lean.Data.PersistentHashSet
import all Lean.Data.PersistentHashSet
public import Definitions.hex_ba.hex_f8.Def_VerifiedHAMT_Set
public import Theorems.hex_19.hex_41.Thm_VerifiedHAMT_Map_toRaw_ofRaw

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Set
variable {α : Type u} [BEq α] [Hashable α]
theorem solution (raw : Lean.PersistentHashSet α)
    (valid : Valid raw.set) (unique : Unique raw.set.root) :
    (ofRaw raw valid unique).toRaw = raw := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
