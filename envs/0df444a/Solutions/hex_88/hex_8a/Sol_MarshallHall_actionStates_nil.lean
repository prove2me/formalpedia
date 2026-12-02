-- Prove2me | solution 1 for MarshallHall.actionStates_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:41.176249+00:00
-- url     : https://prove2.me/submissions/855ee39b-fcce-4dbd-9dab-7efe03f7a3bb

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]
namespace MarshallHall
theorem _root_.solution : actionStates ([] : List (α × Bool)) = [1] := rfl
end MarshallHall
