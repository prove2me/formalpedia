-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.spanningTreeCount_eq_zero_of_not_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:24.711232+00:00
-- url     : https://prove2.me/submissions/0458ee16-8e4b-45cb-9bda-8317a142c5a9

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
import Theorems.hex_cb.hex_1c.Thm_SquareMaximality_Multigraph_LabeledMultigraph_IsSpanningTree_ambient_connected
import Theorems.hex_07.hex_a0.Thm_SquareMaximality_Multigraph_LabeledMultigraph_spanningTreeCount_pos_iff

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution [Fintype V] [Finite E]
    (hG : ¬G.Connected) : G.spanningTreeCount = 0 := by
  letI := Fintype.ofFinite E
  by_contra hne
  have hpos : 0 < G.spanningTreeCount := Nat.pos_of_ne_zero hne
  obtain ⟨F, hF⟩ := G.spanningTreeCount_pos_iff.mp hpos
  exact hG hF.ambient_connected
end SquareMaximality.Multigraph.LabeledMultigraph
