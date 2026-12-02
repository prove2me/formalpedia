-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.roseAllArrow_card_le_euler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:26:21.569517+00:00
-- url     : https://prove2.me/submissions/4a9ec469-5d9b-42f6-aa1c-7f3e58d06a1a

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Theorems.hex_e0.hex_1e.Thm_MarshallHall_GeneralGrushko_roseEdge_card
import Theorems.hex_33.hex_f6.Thm_MarshallHall_GeneralGrushko_roseVertex_card
import Theorems.hex_fb.hex_f5.Thm_MarshallHall_GeneralGrushko_roseWords_length_le
import Theorems.hex_55.hex_21.Thm_MarshallHall_GeneralGrushko_roseAllArrow_card_eq_roseEdge_card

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
    Fintype.card (AllArrow (V := RoseVertex w)) ≤
      2 * (n + Fintype.card (RoseVertex w) - 1) := by
  rw [roseAllArrow_card_eq_roseEdge_card, roseEdge_card, roseVertex_card]
  have hwords := roseWords_length_le w
  omega
end MarshallHall.GeneralGrushko
