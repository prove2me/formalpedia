-- Prove2me | solution 1 for MarshallHall.wordValue_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:35.183398+00:00
-- url     : https://prove2.me/submissions/75898da3-d09b-4cfd-be0f-97c32d2064e1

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
theorem _root_.solution : wordValue ([] : List (α × Bool)) = 1 := rfl
end MarshallHall
