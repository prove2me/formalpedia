-- Prove2me | solution 1 for Kisage.protocol_initial_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:20:51.833366+00:00
-- url     : https://prove2.me/submissions/a4f37ed7-6660-482d-8b0b-b052eab484da

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution (obs : Observed) (owner : Option OwnerEntry)
    (reservation : Option ActorID) (foreignPending : Option OwnerEntry) (history : Option ActorID)
    (hHistory : EntryProvenance history owner) (hExclusive : reservation ≠ none → owner = none) :
    ProtocolInvariant (initialProtocolState obs owner reservation foreignPending history) := by
  constructor <;> simp_all [initialProtocolState]
end Kisage
