-- Prove2me | solution 1 for MarshallHall.mem_corePoints_of_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:55:09.360837+00:00
-- url     : https://prove2.me/submissions/72533a06-585a-4ddb-89ba-1ed8ecec2720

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
    {S : Finset (FreeGroup α)} {g s : FreeGroup α}
    (hs : s ∈ S) (x : FreeGroup α) (hx : x ∈ allActionStates s.toWord) :
    x ∈ corePoints S g := by
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, hx⟩)
end MarshallHall
