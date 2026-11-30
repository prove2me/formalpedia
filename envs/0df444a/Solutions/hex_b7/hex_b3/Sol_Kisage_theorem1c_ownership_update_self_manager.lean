-- Prove2me | solution 1 for Kisage.theorem1c_ownership_update_self_manager
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:08:21.418503+00:00
-- url     : https://prove2.me/submissions/660aaa00-4a46-4e03-88c2-402269786e22

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode) (p : PathID) (entry : OwnerEntry) (createsPending : Bool)
    (hUpd : (planPath inp mode).ownershipUpdate = some (.upsert p entry createsPending)) :
    entry.manager = inp.actor := by
  change buildOwnershipUpdate inp.path inp.actor (planPath inp mode).decision (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs = some (.upsert p entry createsPending) at hUpd
  unfold buildOwnershipUpdate at hUpd
  cases entry
  cases hDec : (planPath inp mode).decision <;>
    cases hAct : (planPath inp mode).action <;>
    cases hDecl : inp.declared <;>
    cases hVirt : (planPath inp mode).recovery.virtualOwner <;>
    cases hObs : inp.obs <;>
    simp_all
end Kisage
