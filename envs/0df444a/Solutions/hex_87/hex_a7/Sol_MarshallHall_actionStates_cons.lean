-- Prove2me | solution 1 for MarshallHall.actionStates_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:51.167162+00:00
-- url     : https://prove2.me/submissions/5a0b0e1c-aa88-4c02-951f-55f0ac5ec435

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
theorem _root_.solution (x : α × Bool) (w : List (α × Bool)) :
    actionStates (x :: w) = actionStates w ++ [signedLetter x * wordValue w] := rfl
end MarshallHall
