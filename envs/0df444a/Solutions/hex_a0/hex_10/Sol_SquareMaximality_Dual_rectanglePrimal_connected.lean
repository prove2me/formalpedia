-- Prove2me | solution 1 for SquareMaximality.Dual.rectanglePrimal_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:35:27.838449+00:00
-- url     : https://prove2.me/submissions/7b86072e-989e-4d6b-947f-c6a08e926c01

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Theorems.hex_ef.hex_8f.Thm_SquareMaximality_Dual_rectanglePrimal_toSimpleGraph
import Theorems.hex_69.hex_fb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_connected_iff_toSimpleGraph_connected


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (rectanglePrimal r s).Connected := by
  rw [LabeledMultigraph.connected_iff_toSimpleGraph_connected,
    rectanglePrimal_toSimpleGraph]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  exact (SimpleGraph.pathGraph_connected r).boxProd
    (SimpleGraph.pathGraph_connected s)
end SquareMaximality.Dual
