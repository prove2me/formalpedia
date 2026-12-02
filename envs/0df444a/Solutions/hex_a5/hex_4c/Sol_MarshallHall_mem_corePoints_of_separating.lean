-- Prove2me | solution 1 for MarshallHall.mem_corePoints_of_separating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:53.763105+00:00
-- url     : https://prove2.me/submissions/bef70e9c-a249-46ff-a88a-6746f63a8b7c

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
theorem _root_.solution [DecidableEq (FreeGroup α)]
    {S : Finset (FreeGroup α)} {g x : FreeGroup α}
    (hx : x ∈ allActionStates g.toWord) : x ∈ corePoints S g := by
  exact Finset.mem_union_right _ hx
end MarshallHall
