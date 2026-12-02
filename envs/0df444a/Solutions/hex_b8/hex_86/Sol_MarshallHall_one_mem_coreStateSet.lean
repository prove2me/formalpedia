-- Prove2me | solution 1 for MarshallHall.one_mem_coreStateSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:54.645115+00:00
-- url     : https://prove2.me/submissions/3725b229-d24d-45a5-939d-9e8d37805d4b

import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Mathlib.GroupTheory.Finiteness
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
import Theorems.hex_bc.hex_e3.Thm_MarshallHall_mem_coreStateSet
import Theorems.hex_a5.hex_4c.Thm_MarshallHall_mem_corePoints_of_separating
import Theorems.hex_af.hex_a1.Thm_MarshallHall_one_mem_allActionStates


set_option autoImplicit true
open Set Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
namespace MarshallHall
theorem _root_.solution [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (S : Finset (FreeGroup α)) (g : FreeGroup α) :
    (Quotient.mk'' (1 : FreeGroup α) : LeftCosetQuotient H) ∈ coreStateSet H S g := by
  apply mem_coreStateSet
  exact mem_corePoints_of_separating (one_mem_allActionStates g.toWord)
end MarshallHall
