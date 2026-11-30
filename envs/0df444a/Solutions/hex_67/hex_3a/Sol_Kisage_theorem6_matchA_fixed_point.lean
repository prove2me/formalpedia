-- Prove2me | solution 1 for Kisage.theorem6_matchA_fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:35:06.658001+00:00
-- url     : https://prove2.me/submissions/306e23c8-3215-4755-b360-b36d11a451c9

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (path : PathID) (actor : ActorID) (val : Value) (orig : Origin) (granted : PermSet) (mode : Mode) :
    let inp : PathInput := {
      path := path
      actor := actor
      declared := some val
      obs := .presentLeaf val
      anc := .clear
      owner := some { manager := actor, origin := orig, lastApplied := val, pending := none }
      granted := granted
      overlap := .none
      hasUnresolvedSelfPending := false
    }
    (planPath inp mode).decision = .noOp ∧
    (planPath inp mode).envOp = none ∧
    (planPath inp mode).metadataCandidate = none ∧
    (planPath inp mode).ownershipUpdate = none := by
  intro inp
  unfold planPath pureRecoverPath classifyPath selectModeKind selectModeAction selectModePerms authorizeSelection buildEnvOp buildMetadataCandidate buildOwnershipUpdate
  simp [inp, isObservationUnknown, isProtectedStructure]
end Kisage
