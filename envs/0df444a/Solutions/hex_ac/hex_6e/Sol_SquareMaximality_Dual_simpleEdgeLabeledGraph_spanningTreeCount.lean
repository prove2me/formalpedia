-- Prove2me | solution 1 for SquareMaximality.Dual.simpleEdgeLabeledGraph_spanningTreeCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:24:59.515639+00:00
-- url     : https://prove2.me/submissions/e57941f3-d1f2-42ba-ad86-d8d21d3e4e9f

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Theorems.hex_e7.hex_b3.Thm_SquareMaximality_Dual_simpleEdgeLabeledGraph_ends_injective
import Theorems.hex_ab.hex_05.Thm_SquareMaximality_Dual_simpleEdgeLabeledGraph_loopless
import Theorems.hex_eb.hex_56.Thm_SquareMaximality_Dual_spanningForestCount_eq_treeCount


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    (simpleEdgeLabeledGraph G).spanningTreeCount = spanningForestCount G := by
  classical
  rw [spanningForestCount_eq_treeCount hG]
  unfold LabeledMultigraph.spanningTreeCount treeCount
  let e := labeledSpanningTreeEquivSimple (simpleEdgeLabeledGraph G)
    (simpleEdgeLabeledGraph_loopless G)
    (simpleEdgeLabeledGraph_ends_injective G)
  have hs : (simpleEdgeLabeledGraph G).toSimpleGraph = G :=
    simpleEdgeLabeledGraph_toSimpleGraph G
  rw [hs] at e
  exact Nat.card_congr e
end SquareMaximality.Dual
