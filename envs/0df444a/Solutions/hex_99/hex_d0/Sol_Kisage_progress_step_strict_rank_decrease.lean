-- Prove2me | solution 1 for Kisage.progress_step_strict_rank_decrease
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:19:23.094252+00:00
-- url     : https://prove2.me/submissions/d398f4bd-bc11-487f-ae11-61abda6ce426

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
    let createInp : PathInput := {
      path := path, actor := actor, declared := some val, obs := .absent, anc := .clear,
      owner := none, granted := permRegular
    }
    let adoptInp : PathInput := {
      path := path, actor := actor, declared := some val, obs := .presentLeaf val, anc := .clear,
      owner := none, granted := permRegular
    }
    let unmanageInp : PathInput := {
      path := path, actor := actor, declared := none, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .modified, lastApplied := val, pending := none },
      granted := permRegular
    }
    let pruneInp : PathInput := {
      path := path, actor := actor, declared := none, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .created, lastApplied := val, pending := none },
      granted := permRegular
    }
    let convergedInp : PathInput := {
      path := path, actor := actor, declared := some val, obs := .presentLeaf val, anc := .clear,
      owner := some { manager := actor, origin := .created, lastApplied := val, pending := none },
      granted := permRegular
    }
    pathRank actor createInp.declared (executeStableStep createInp .apply).obs (executeStableStep createInp .apply).owner <
      pathRank actor createInp.declared createInp.obs createInp.owner ∧
    pathRank actor adoptInp.declared (executeStableStep adoptInp .apply).obs (executeStableStep adoptInp .apply).owner <
      pathRank actor adoptInp.declared adoptInp.obs adoptInp.owner ∧
    pathRank actor unmanageInp.declared (executeStableStep unmanageInp .apply).obs (executeStableStep unmanageInp .apply).owner <
      pathRank actor unmanageInp.declared unmanageInp.obs unmanageInp.owner ∧
    pathRank actor pruneInp.declared (executeStableStep pruneInp .prune).obs (executeStableStep pruneInp .prune).owner <
      pathRank actor pruneInp.declared pruneInp.obs pruneInp.owner ∧
    pathRank actor convergedInp.declared (executeStableStep convergedInp .apply).obs (executeStableStep convergedInp .apply).owner =
      pathRank actor convergedInp.declared convergedInp.obs convergedInp.owner := by
  simp [executeStableStep, planPath, pureRecoverPath, classifyPath, selectModeKind, selectModeAction,
        selectModePerms, requiredPermissions, authorizeSelection, buildEnvOp, buildMetadataCandidate,
        buildOwnershipUpdate, permRegular, permSetOwn, permOwn, permDeleteOwn, permNone,
        PermSet.allows, isObservationUnknown, isProtectedStructure, isMatchA, pathRank]
end Kisage
