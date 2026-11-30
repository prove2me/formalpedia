-- Prove2me | solution 1 for Kisage.apply_alone_and_prune_alone_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:08:17.492481+00:00
-- url     : https://prove2.me/submissions/01995b2a-bcc4-439b-83b7-609f97a5488d

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_7b.hex_ce.Def_Kisage_Convergence

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (path : PathID) (actor : ActorID) (val : Value) :
    let retCreated : PathInput := {
      path := path, actor := actor, declared := none, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .created, lastApplied := val, pending := none },
      granted := permRegular
    }
    let declCreate : PathInput := {
      path := path, actor := actor, declared := some val, obs := .absent, anc := .clear,
      owner := none, granted := permRegular
    }
    let retModified : PathInput := {
      path := path, actor := actor, declared := none, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .modified, lastApplied := val, pending := none },
      granted := permRegular
    }
    let afterApplyOnCreated := executeStableStep retCreated .apply
    let afterPruneOnCreate := executeStableStep declCreate .prune
    let afterPruneOnModified := executeStableStep retModified .prune
    (planPath retCreated .apply).selection = .deferred ∧
    isMatchA actor afterApplyOnCreated.declared afterApplyOnCreated.obs afterApplyOnCreated.owner = false ∧
    pathRank actor afterApplyOnCreated.declared afterApplyOnCreated.obs afterApplyOnCreated.owner = 2 ∧
    isMatchA actor afterPruneOnCreate.declared afterPruneOnCreate.obs afterPruneOnCreate.owner = false ∧
    isMatchA actor afterPruneOnModified.declared afterPruneOnModified.obs afterPruneOnModified.owner = false := by
  simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
        selectModePerms, authorizeSelection, buildEnvOp, buildMetadataCandidate,
        buildOwnershipUpdate, permNone, isObservationUnknown, isProtectedStructure, isMatchA, pathRank]
end Kisage
