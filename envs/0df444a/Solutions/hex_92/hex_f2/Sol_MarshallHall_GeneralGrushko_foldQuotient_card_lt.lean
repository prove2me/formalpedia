-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldQuotient_card_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:17:55.562254+00:00
-- url     : https://prove2.me/submissions/b2c416bd-d4fc-48d4-a04f-77a6a12a26a6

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
theorem _root_.solution {a b : V} (hab : a ≠ b) :
    Fintype.card (Quotient (foldSetoid a b)) < Fintype.card V := by
  classical
  let f : V → Quotient (foldSetoid a b) := Quotient.mk (foldSetoid a b)
  have hsurj : Function.Surjective f := Quotient.mk_surjective
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    apply hab
    apply hinj
    exact Quotient.sound (Relation.EqvGen.rel a b ⟨rfl, rfl⟩)
  exact Fintype.card_lt_of_surjective_not_injective f hsurj hnotinj
end MarshallHall.GeneralGrushko
