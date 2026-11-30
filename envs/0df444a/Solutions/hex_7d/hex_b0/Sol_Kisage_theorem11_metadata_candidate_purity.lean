-- Prove2me | solution 1 for Kisage.theorem11_metadata_candidate_purity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:46:05.381954+00:00
-- url     : https://prove2.me/submissions/b0c7ca07-1984-408c-a6b7-87722381559d

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode)
    (hMeta : (planPath inp mode).metadataCandidate.isSome = true) :
    (planPath inp mode).envOp = none ∧
    ∀ u, (planPath inp mode).ownershipUpdate = some u → u.createsPending = false := by
  change (buildMetadataCandidate inp.path (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs).isSome = true at hMeta
  change buildEnvOp inp.path (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs = none ∧
         ∀ u, buildOwnershipUpdate inp.path inp.actor (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs = some u → u.createsPending = false
  unfold buildMetadataCandidate at hMeta
  unfold buildEnvOp buildOwnershipUpdate
  cases hDec : (planPath inp mode).decision <;> simp [hDec] at hMeta ⊢
  cases hAct : (planPath inp mode).action <;>
    cases hDecl : inp.declared <;>
    cases hVirt : (planPath inp mode).recovery.virtualOwner <;>
    cases hObs : inp.obs <;>
    simp [hAct, hDecl, hVirt, hObs, OwnershipUpdate.createsPending] at hMeta ⊢
end Kisage
