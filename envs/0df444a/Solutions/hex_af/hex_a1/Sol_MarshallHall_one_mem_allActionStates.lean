-- Prove2me | solution 1 for MarshallHall.one_mem_allActionStates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:09.741746+00:00
-- url     : https://prove2.me/submissions/a1e88574-c7f7-4e77-bf9f-24bbd4823525

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Theorems.hex_4b.hex_df.Thm_MarshallHall_one_mem_actionStates
import Theorems.hex_6d.hex_ed.Thm_MarshallHall_actionStates_subset_allActionStates

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]
namespace MarshallHall
theorem _root_.solution (w : List (α × Bool)) :
    (1 : FreeGroup α) ∈ allActionStates w := by
  exact actionStates_subset_allActionStates w 1 (one_mem_actionStates w)
end MarshallHall
