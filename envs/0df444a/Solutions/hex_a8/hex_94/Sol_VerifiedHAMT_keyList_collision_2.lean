-- Prove2me | solution 2 for VerifiedHAMT.keyList_collision
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:36.158977+00:00
-- url     : https://prove2.me/submissions/5e1f990f-6f00-4828-a7a1-99ebe30734ec

module
public import Definitions.hex_69.hex_06.Def_VerifiedHAMT_Basic
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Definitions.hex_a7.hex_2b.Def_VerifiedHAMT_Size
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open Lean.PersistentHashMap
variable {α : Type u} {β : Type v}
theorem solution {keys : Array α} {vals : Array β}
    {hsz : keys.size = vals.size} : keyList (.collision keys vals hsz) = keys.toList := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
