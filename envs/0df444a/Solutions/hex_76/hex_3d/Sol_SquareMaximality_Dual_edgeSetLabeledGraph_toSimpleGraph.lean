-- Prove2me | solution 1 for SquareMaximality.Dual.edgeSetLabeledGraph_toSimpleGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:56:40.782931+00:00
-- url     : https://prove2.me/submissions/c1ab8269-a80c-428e-ab1a-16e762c3437e

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} (G : SimpleGraph V) :
    (edgeSetLabeledGraph G).toSimpleGraph = G := by
  ext u v
  constructor
  · rintro ⟨_, e, he⟩
    have he' := e.2
    change e.1 = s(u, v) at he
    rw [he, SimpleGraph.mem_edgeSet] at he'
    exact he'
  · intro huv
    refine ⟨huv.ne, ⟨s(u, v), ?_⟩, rfl⟩
    rw [SimpleGraph.mem_edgeSet]
    exact huv
end SquareMaximality.Dual
