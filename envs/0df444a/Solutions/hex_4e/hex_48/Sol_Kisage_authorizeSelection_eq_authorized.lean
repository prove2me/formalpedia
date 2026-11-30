-- Prove2me | solution 1 for Kisage.authorizeSelection_eq_authorized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:00:28.221881+00:00
-- url     : https://prove2.me/submissions/311cb3a6-63e2-4352-b295-8c116a2a67cf

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (sel : SelectionKind) (reqPerms granted : PermSet)
    (hAuth : authorizeSelection sel reqPerms granted = .authorized) :
    sel = .candidate ∧ PermSet.allows granted reqPerms = true := by
  unfold authorizeSelection at hAuth
  cases sel with
  | noOp | deferred | blocker => contradiction
  | candidate =>
    by_cases hPerm : PermSet.allows granted reqPerms = true
    · exact ⟨rfl, hPerm⟩
    · simp [hPerm] at hAuth
end Kisage
