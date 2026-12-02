-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.removeAllArrow_card_eq_removedEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:28:30.472375+00:00
-- url     : https://prove2.me/submissions/380aef02-2aba-4d2a-bc82-f96322f0f1ed

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : V}
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) :
    Fintype.card (@AllArrow (RemovedVertex v) (removeQuiver e₀ ha hn)) =
      Fintype.card (RemovedEdge (V := V) e₀) := by
  exact Fintype.card_congr (removeAllArrowEquivEdge e₀ ha hn)
end MarshallHall.GeneralGrushko
