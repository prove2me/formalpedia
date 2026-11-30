-- Prove2me | solution 1 for VerifiedHAMT.Map.findD_eq_of_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T08:03:31.829053+00:00
-- url     : https://prove2.me/submissions/1096e35b-26a8-46f7-ba98-331dd69ff8c2

module
public import Definitions.hex_d5.hex_9f.Def_VerifiedHAMT_InsertProofs
public import Definitions.hex_07.hex_f5.Def_VerifiedHAMT_ContainsThenInsert
public import Definitions.hex_bf.hex_53.Def_VerifiedHAMT_Find
public import Lean.Data.PersistentHashMap
import all Lean.Data.PersistentHashMap
public import Batteries.Tactic.Alias
public import Definitions.hex_21.hex_ca.Def_VerifiedHAMT_Map
public import Theorems.hex_4c.hex_8b.Thm_VerifiedHAMT_findD_eq_of_mapsTo


set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT
open VerifiedHAMT.Map
variable {α : Type u} {β : Type v} [BEq α] [Hashable α]
namespace VerifiedHAMT.Map
theorem _root_.solution [LawfulBEq α] (map : Map α β)
    (key : α) (value fallback : β) (hb : map.MapsTo key value) :
    map.findD key fallback = value :=
  VerifiedHAMT.findD_eq_of_mapsTo map.toRaw map.valid map.unique key value fallback hb
end VerifiedHAMT.Map
