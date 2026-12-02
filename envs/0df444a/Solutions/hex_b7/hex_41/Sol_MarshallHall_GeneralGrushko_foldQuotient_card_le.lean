-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldQuotient_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:48.785179+00:00
-- url     : https://prove2.me/submissions/3a8e1f01-183a-4bfd-9038-00d0a7b9f2f0

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (a b : V) :
    Fintype.card (Quotient (foldSetoid a b)) ≤ Fintype.card V := by
  classical
  exact Fintype.card_le_of_surjective (Quotient.mk (foldSetoid a b))
    Quotient.mk_surjective
end MarshallHall.GeneralGrushko
