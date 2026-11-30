-- Prove2me | solution 1 for Kisage.theorem1_recovery_scope_and_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:23:00.833746+00:00
-- url     : https://prove2.me/submissions/43f4e997-8293-4571-aafe-9f74c0a3678c

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (actor : ActorID) (owner : Option OwnerEntry) (obs : Observed) (anc : AncestorStatus) (granted : PermSet)
    (hAuth : (pureRecoverPath actor owner obs anc granted).authorized = true) :
    PermSet.allows granted permOwn = true ∧
    ∃ e, owner = some e ∧ (e.manager != actor) = false ∧ e.pending.isSome = true := by
  unfold pureRecoverPath at hAuth
  cases owner with
  | none => contradiction
  | some e =>
    by_cases hMgr : (e.manager != actor) = true
    · simp [hMgr] at hAuth
    · simp only [Bool.not_eq_true] at hMgr
      simp only [hMgr, Bool.false_eq_true, ↓reduceIte] at hAuth
      cases hPend : e.pending with
      | none => simp [hPend] at hAuth
      | some pend =>
        simp only [hPend] at hAuth
        cases hClass : classifyPendingIntent actor pend obs anc with
        | mk kind candAfter =>
          simp only [hClass] at hAuth
          cases candAfter with
          | none => contradiction
          | some nextOwner =>
            by_cases hPerm : PermSet.allows granted permOwn = true
            · exact ⟨hPerm, e, rfl, hMgr, by rw [hPend]; rfl⟩
            · simp [hPerm] at hAuth
end Kisage
