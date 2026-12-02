-- Prove2me | solution 1 for SquareMaximality.Dual.eq_or_rectanglePrimal_adj_of_incident
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:29:53.839256+00:00
-- url     : https://prove2.me/submissions/191c57c7-7611-4776-a3a6-c0106935feb4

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
    {r s : ℕ} {p q : Fin r × Fin s} {e : RectangleEdge r s}
    (hp : PrimalIncident p e) (hq : PrimalIncident q e) :
    p = q ∨ (rectanglePrimal r s).toSimpleGraph.Adj p q := by
  by_cases hpq : p = q
  · exact Or.inl hpq
  · right
    refine ⟨hpq, e, ?_⟩
    cases e with
    | horizontal e =>
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact (hpq rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hpq rfl).elim
    | vertical e =>
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact (hpq rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hpq rfl).elim
end SquareMaximality.Dual
