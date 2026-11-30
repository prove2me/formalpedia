-- Prove2me | solution 1 for Kisage.protocol_recovery_stabilize_before_persist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:00:11.1292+00:00
-- url     : https://prove2.me/submissions/afa80eaf-2992-4400-9d33-d06c4ec6c0e5

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    {s s' : ProtocolState} {actor : ActorID} {granted : PermSet}
    (hInv : ProtocolInvariant s) (h : Step s (.recover actor granted) s') :
    s.targetStabilized = true ∧ s.durableEnv = s.visibleEnv ∧
      s'.visibleEnv = s.visibleEnv := by
  cases h
  exact ⟨‹_›, hInv.stabilizedEnvironment ‹_›, rfl⟩
end Kisage
