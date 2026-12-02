-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.reducedTupleRose_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:23:07.081181+00:00
-- url     : https://prove2.me/submissions/e1f1ea93-e5e6-4680-a20f-6633fef559c2

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Theorems.hex_62.hex_6e.Thm_MarshallHall_GeneralGrushko_roseMarkedGraph_read
import Theorems.hex_fa.hex_06.Thm_MarshallHall_GeneralGrushko_factorWordProd_binaryReducedLetters


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (x : Fin n → G ∗ H) :
    (reducedTupleRose x).read = x := by
  funext i
  change (roseMarkedGraph (fun i => binaryReducedLetters (x i))).read i = x i
  rw [roseMarkedGraph_read]
  exact factorWordProd_binaryReducedLetters (x i)
end MarshallHall.GeneralGrushko
