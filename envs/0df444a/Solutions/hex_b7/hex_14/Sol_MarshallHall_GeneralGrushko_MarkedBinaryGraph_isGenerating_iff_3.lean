-- Prove2me | solution 3 for MarshallHall.GeneralGrushko.MarkedBinaryGraph.isGenerating_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:20.230484+00:00
-- url     : https://prove2.me/submissions/3b703907-0192-403c-96d9-eb0c3e705b68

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold M.IsGenerating; try unfold Subgroup.closure; try unfold Set.range; first | tauto | simp_all | grind | aesop)
