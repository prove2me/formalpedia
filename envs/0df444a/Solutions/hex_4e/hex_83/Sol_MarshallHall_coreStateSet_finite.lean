-- Prove2me | solution 1 for MarshallHall.coreStateSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:55:23.095814+00:00
-- url     : https://prove2.me/submissions/1374e29f-8cc9-4698-8917-fae18d475133

import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Mathlib.GroupTheory.Finiteness
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation

set_option autoImplicit true
open Set Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
namespace MarshallHall
theorem _root_.solution [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (S : Finset (FreeGroup α)) (g : FreeGroup α) :
    (coreStateSet H S g).Finite := by
  exact (Finset.finite_toSet (corePoints S g)).image _
end MarshallHall
