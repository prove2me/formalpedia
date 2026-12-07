-- Prove2me | solution 2 for MarshallHall.GeneralGrushko.MarkedBinaryGraph.isGenerating_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:07:26.170147+00:00
-- url     : https://prove2.me/submissions/dd413d72-a8ec-4b75-b465-ca5ae8775c3e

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
theorem solution :
    M.IsGenerating ↔ Subgroup.closure (Set.range
      (M.labeling.loopRead M.loops)) = ⊤ := by 
  exact Iff.rfl
