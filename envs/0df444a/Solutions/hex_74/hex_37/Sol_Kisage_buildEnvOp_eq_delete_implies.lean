-- Prove2me | solution 1 for Kisage.buildEnvOp_eq_delete_implies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:21:17.013182+00:00
-- url     : https://prove2.me/submissions/61eddb7a-a8d0-4d00-9558-fa0bdbe7de4f

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (p : PathID) (v : Value)
    (hDel : buildEnvOp path dec act declared virtualOwner obs = some (.delete p v)) :
    dec = .authorized ∧ act = .deleteLeaf ∧ declared = none := by
  cases dec <;> cases act <;> cases declared <;> cases virtualOwner <;> cases obs <;> simp_all [buildEnvOp]
end Kisage
