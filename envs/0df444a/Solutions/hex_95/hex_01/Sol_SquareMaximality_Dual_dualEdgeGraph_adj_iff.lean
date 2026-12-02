-- Prove2me | solution 1 for SquareMaximality.Dual.dualEdgeGraph_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:33.806828+00:00
-- url     : https://prove2.me/submissions/eb94922f-25a3-46d1-adc1-66266e45e870

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {r s : ℕ} {X : Finset (Fin r × Fin s)}
    (u v : RectangleDualVertex r s) :
    (dualEdgeGraph X).Adj u v ↔
      u ≠ v ∧ ∃ e ∈ vacancyDualEdges X, (rectangleDual r s).IsLink e u v :=
  Iff.rfl
end SquareMaximality.Dual
