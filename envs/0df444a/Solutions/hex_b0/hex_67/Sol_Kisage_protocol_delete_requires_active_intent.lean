-- Prove2me | solution 1 for Kisage.protocol_delete_requires_active_intent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:08:55.523844+00:00
-- url     : https://prove2.me/submissions/05199dc3-7391-43ad-88aa-67fed4a1dc88

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    {s s' : ProtocolState} {path : PathID} {actor : ActorID} {value : Value}
    (h : Step s (.providerApply (.delete path actor value)) s') :
    s.active = some (.delete path actor value) ∧
    s.storeEntry = some (EnvExecution.delete path actor value).intentEntry ∧
    s.visibleEnv = .presentLeaf value ∧ s'.visibleEnv = .absent ∧ s.gate.blocked = false := by
  cases h
  exact ⟨‹_›, ‹_›, ‹_›, rfl, ‹_›⟩
end Kisage
