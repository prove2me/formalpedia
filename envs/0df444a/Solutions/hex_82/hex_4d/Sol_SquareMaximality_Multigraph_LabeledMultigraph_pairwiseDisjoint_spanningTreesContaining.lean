-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.pairwiseDisjoint_spanningTreesContaining
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:30:37.976818+00:00
-- url     : https://prove2.me/submissions/bf3f20fa-e46c-4423-906a-91b139ff9935

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Algebra.BigOperators.Field
import Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E ι : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E] [Fintype ι]
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.incompatibleDecidableEqEdge
omit [Fintype ι]
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution
    {F : ι → Finset E} (hF : G.PairwiseIncompatible F) :
    Set.PairwiseDisjoint Set.univ (G.spanningTreesContaining ∘ F) := by
  intro i _ j _ hij
  change Disjoint (G.spanningTreesContaining (F i))
    (G.spanningTreesContaining (F j))
  rw [Finset.disjoint_left]
  intro T hi hj
  apply hF hij
  refine ⟨T, ?_⟩
  intro e he
  rcases Finset.mem_union.mp he with hei | hej
  · exact (Finset.mem_filter.mp hi).2 hei
  · exact (Finset.mem_filter.mp hj).2 hej
end SquareMaximality.Multigraph.LabeledMultigraph
