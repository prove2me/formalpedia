-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryReducedWord_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:07:25.2173+00:00
-- url     : https://prove2.me/submissions/bcdee3b9-cced-4c33-9083-e61a36bed92e

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (x : G ∗ H) :
    Monoid.CoprodI.Word.prod (binaryReducedWord (G := G) (H := H) x) =
      binaryToIndexed x := by
  classical
  change (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)).symm
      (binaryReducedWord (G := G) (H := H) x) = binaryToIndexed x
  rw [binaryReducedWord]
  exact (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)).symm_apply_apply
    (binaryToIndexed x)
end MarshallHall.GeneralGrushko
