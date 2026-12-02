-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldOriginalEdge_label
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:51.435916+00:00
-- url     : https://prove2.me/submissions/375a3303-43e8-416a-92ed-4f202ea411c6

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
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    unfoldEdgeLabel L e₀ (Sum.inl (allArrowOf e)) = L.label e := by
  rfl
end MarshallHall.GeneralGrushko
