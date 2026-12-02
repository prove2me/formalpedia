-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.MarkedBinaryGraph.isGenerating_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:46.835309+00:00
-- url     : https://prove2.me/submissions/6b6da3c6-4320-43da-ab0d-91e8382504c7

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
namespace MarshallHall.GeneralGrushko.MarkedBinaryGraph
theorem _root_.solution :
    M.IsGenerating ↔ Subgroup.closure (Set.range
      (M.labeling.loopRead M.loops)) = ⊤ :=
  Iff.rfl
end MarshallHall.GeneralGrushko.MarkedBinaryGraph
