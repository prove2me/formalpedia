-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryRunTag_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:31.955472+00:00
-- url     : https://prove2.me/submissions/00bc9ab5-d57c-423e-8bd3-3aedee51bb93

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : List (Sum G H)} (hv : v ≠ [])
    (hc : v.IsChain (fun a b => binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) b)) :
    binarySumIndex (G := G) (H := H) (binaryRunTag v hv) =
      binarySumIndex (G := G) (H := H) (v.head hv) := by
  unfold binaryRunTag
  split
  · rename_i hhead
    rw [hhead]
    rfl
  · rename_i hhead
    rw [hhead]
    rfl
end MarshallHall.GeneralGrushko
