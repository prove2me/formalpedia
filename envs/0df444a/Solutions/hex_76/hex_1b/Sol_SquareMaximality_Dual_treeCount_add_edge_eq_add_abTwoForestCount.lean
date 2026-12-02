-- Prove2me | solution 1 for SquareMaximality.Dual.treeCount_add_edge_eq_add_abTwoForestCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:24:23.264157+00:00
-- url     : https://prove2.me/submissions/c23e4eb6-4811-40e1-a6e6-8ab4816c857f

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (hnotadj : ¬G.Adj a b) :
    treeCount (G ⊔ SimpleGraph.edge a b) =
      treeCount G + abTwoForestCount G a b := by
  unfold treeCount abTwoForestCount
  rw [← Nat.card_sum]
  exact Nat.card_congr (addedEdgeTreeEquiv hG hab hnotadj)
end SquareMaximality.Dual
