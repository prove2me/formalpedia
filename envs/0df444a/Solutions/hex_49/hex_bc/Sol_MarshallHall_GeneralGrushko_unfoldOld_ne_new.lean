-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldOld_ne_new
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:24:08.350501+00:00
-- url     : https://prove2.me/submissions/74a6e355-f75f-477e-a868-29fbe6379107

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (a : V) : unfoldOld a ≠ unfoldNew a := by
  intro h
  cases h
end MarshallHall.GeneralGrushko
