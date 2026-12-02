-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryRuns_flatten
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:13:19.922521+00:00
-- url     : https://prove2.me/submissions/54c43a97-d98b-44df-8cc9-4ec40f2b2760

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
theorem _root_.solution (u : List (Sum G H)) :
    (binaryRuns (G := G) (H := H) u).flatten = u := by
  exact List.flatten_splitBy (sameBinaryFactor (G := G) (H := H)) u
end MarshallHall.GeneralGrushko
