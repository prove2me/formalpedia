-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.roseAllArrow_card_eq_roseEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:26.843605+00:00
-- url     : https://prove2.me/submissions/7c1bec31-7a1d-4c66-b2dc-1a983a3bab3b

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (w : Fin n → List (Sum G H)) :
    Fintype.card (AllArrow (V := RoseVertex w)) = Fintype.card (RoseEdge w) := by
  exact Fintype.card_congr (roseAllArrowEquiv w)
end MarshallHall.GeneralGrushko
