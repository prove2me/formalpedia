-- Prove2me | solution 1 for Kisage.theorem10b_unresolved_pending_prevents_deferred_release
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:46:17.958275+00:00
-- url     : https://prove2.me/submissions/c0c7b632-522e-4a44-93d8-bdb97307036e

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (actor : ActorID) (desired : Value) (obs : Observed) (anc : AncestorStatus) (mode : Mode) :
    let sc := classifyPath actor (some desired) obs anc none .retiredModifiedPendingRelease true
    sc = .unresolvedPending ∧ selectModeKind sc mode = .blocker := by
  intro sc
  cases mode <;> simp [sc, classifyPath, selectModeKind]
end Kisage
