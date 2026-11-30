-- Prove2me | solution 1 for Kisage.pureRecoverPath_unconfirmed_create_demoted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:22:52.666926+00:00
-- url     : https://prove2.me/submissions/99e5dba1-467e-4975-99fd-0d08e23df091

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (actor : ActorID) (e e' : OwnerEntry) (pend : PendingIntent)
    (obs : Observed) (anc : AncestorStatus) (granted : PermSet)
    (hPend : e.pending = some pend)
    (hPrev : pend.previousEntry = none)
    (hVirt : (pureRecoverPath actor (some e) obs anc granted).virtualOwner = some e')
    (hSettled : e'.pending = none) :
    e'.origin = .modified := by
  unfold pureRecoverPath at hVirt
  by_cases hMgr : (e.manager != actor) = true
  · simp [hMgr] at hVirt
    subst hVirt
    rw [hPend] at hSettled
    contradiction
  · simp only [Bool.not_eq_true] at hMgr
    simp only [hMgr, Bool.false_eq_true, ↓reduceIte, hPend] at hVirt
    unfold classifyPendingIntent at hVirt
    rw [hPrev] at hVirt
    by_cases hUnk : isObservationUnknown obs anc = true
    · simp [hUnk] at hVirt
      subst hVirt
      rw [hPend] at hSettled
      contradiction
    · simp only [Bool.not_eq_true] at hUnk
      simp only [hUnk, Bool.false_eq_true, ↓reduceIte] at hVirt
      by_cases hAnc : (anc != .clear) = true
      · simp [hAnc] at hVirt
        subst hVirt
        rw [hPend] at hSettled
        contradiction
      · simp only [Bool.not_eq_true] at hAnc
        simp only [hAnc, Bool.false_eq_true, ↓reduceIte] at hVirt
        cases hOp : pend.op <;> cases hTgt : pend.target <;> cases hObs : obs <;>
          simp [hOp, hTgt, hObs] at hVirt
        all_goals (
          try (subst hVirt; rw [hPend] at hSettled; contradiction)
        )
        · by_cases hPerm : PermSet.allows granted permOwn = true
          · simp [hPerm] at hVirt
          · simp [hPerm] at hVirt
            subst hVirt
            rw [hPend] at hSettled
            contradiction
        · rename_i t v
          by_cases hEq : v = t
          · simp only [hEq, ↓reduceIte] at hVirt
            by_cases hPerm : PermSet.allows granted permOwn = true
            · simp [hPerm] at hVirt
              subst hVirt
              rfl
            · simp [hPerm] at hVirt
              subst hVirt
              rw [hPend] at hSettled
              contradiction
          · simp [hEq] at hVirt
            subst hVirt
            rw [hPend] at hSettled
            contradiction
end Kisage
