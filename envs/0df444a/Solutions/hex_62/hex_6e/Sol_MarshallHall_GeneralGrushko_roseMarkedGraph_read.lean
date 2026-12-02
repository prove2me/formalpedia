-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.roseMarkedGraph_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:41.416194+00:00
-- url     : https://prove2.me/submissions/4d377fcb-ab1d-4ae8-b85a-01568d7d2ff7

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Theorems.hex_08.hex_3e.Thm_MarshallHall_GeneralGrushko_roseForwardPath_read

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (w : Fin n → List (Sum G H)) :
    (roseMarkedGraph w).read = factorWordProd ∘ w := by
  funext i
  exact roseForwardPath_read w i
end MarshallHall.GeneralGrushko
