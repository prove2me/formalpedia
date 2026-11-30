-- Prove2me | solution 1 for Kisage.retired_modified_migration_lemma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:08:22.773826+00:00
-- url     : https://prove2.me/submissions/5376e38f-ee11-4aff-aa22-aec35906a742

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (oldPath newPath : PathID) (actor : ActorID) (oldVal desired : Value) :
    let oldInp : PathInput := {
      path := oldPath, actor := actor, declared := none,
      obs := .absent, anc := .clear,
      owner := some { manager := actor, origin := .modified, lastApplied := oldVal, pending := none },
      granted := permRegular, overlap := .none, hasUnresolvedSelfPending := false
    }
    let oldUnknownInp : PathInput := { oldInp with obs := .unknown }
    let oldNoPermInp : PathInput := { oldInp with granted := permNone }
    let newPass1 : PathInput := {
      path := newPath, actor := actor, declared := some desired,
      obs := .presentLeaf desired, anc := .clear, owner := none,
      granted := permRegular, overlap := .retiredModifiedPendingRelease, hasUnresolvedSelfPending := false
    }
    let newPass2Migrated : PathInput := { newPass1 with overlap := .none, obs := .presentLeaf desired }
    let newPass2Unmigrated : PathInput := { newPass1 with overlap := .none, obs := .presentRecord }
    (planPath newPass1 .apply).stateClass = .deferredUntilRelease ∧
    (planPath newPass1 .apply).decision = .deferred ∧
    (executeStableStep oldInp .apply).owner = none ∧
    (gateBatch [planPath oldUnknownInp .apply, planPath newPass1 .apply] false false).blocked = true ∧
    (gateBatch [planPath oldNoPermInp .apply, planPath newPass1 .apply] false false).blocked = true ∧
    isMatchA actor (some desired) (executeStableStep newPass2Migrated .apply).obs (executeStableStep newPass2Migrated .apply).owner = true ∧
    (planPath newPass2Unmigrated .apply).stateClass = .declaredConflict ∧
    (planPath newPass2Unmigrated .apply).decision = .blocker := by
  simp [executeStableStep, gateBatch, isBlockingDecision, planPath, pureRecoverPath, classifyPath,
        selectModeKind, selectModeAction, selectModePerms, requiredPermissions, authorizeSelection,
        buildEnvOp, buildMetadataCandidate, buildOwnershipUpdate, permRegular, permOwn, permNone,
        PermSet.allows, isObservationUnknown, isProtectedStructure, isMatchA]
end Kisage
