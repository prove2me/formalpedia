-- Prove2me | solution 1 for Kisage.theorem8_deferred_perm_free
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:45:12.85396+00:00
-- url     : https://prove2.me/submissions/e5514a7a-5c22-4cde-b804-254925cf5ba9

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (sel : SelectionKind) (reqPerms granted : PermSet)
    (hSel : sel = .deferred ∨ sel = .noOp) :
    authorizeSelection sel reqPerms granted ≠ .policyDenied := by
  rcases hSel with rfl | rfl <;> intro h <;> contradiction
end Kisage
