-- Prove2me | solution 1 for MarshallHall.rightMulEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:06.641944+00:00
-- url     : https://prove2.me/submissions/664c747a-0bad-498c-8273-10b484eb45c4

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Fintype
import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Group G]
namespace MarshallHall
theorem _root_.solution (H : Subgroup G) (a x : G) :
    rightMulEquiv H a (Quotient.mk'' x) = Quotient.mk'' (x * a) := rfl
end MarshallHall
