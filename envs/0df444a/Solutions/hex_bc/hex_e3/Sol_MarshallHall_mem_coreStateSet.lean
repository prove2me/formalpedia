-- Prove2me | solution 1 for MarshallHall.mem_coreStateSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:55:08.471155+00:00
-- url     : https://prove2.me/submissions/20ed0213-8938-470f-ae0d-dd2b82e211d4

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
    {H : Subgroup (FreeGroup α)} {S : Finset (FreeGroup α)} {g x : FreeGroup α}
    (hx : x ∈ corePoints S g) :
    (Quotient.mk'' x : LeftCosetQuotient H) ∈ coreStateSet H S g := by
  exact ⟨x, hx, rfl⟩
end MarshallHall
