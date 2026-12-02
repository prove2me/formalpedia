-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.symmLabel_eq_allArrowLabel_oriented
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:28.414217+00:00
-- url     : https://prove2.me/submissions/66184727-8928-4b28-84c3-b8b9162db1eb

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
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    L.symmLabel e = allArrowLabel L (symmOrientedArrow e) := by
  cases e with
  | inl f => rfl
  | inr f =>
      exact (L.reverse_label f).symm
end MarshallHall.GeneralGrushko
