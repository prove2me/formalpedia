-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.simpleGraphOn_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:06.490694+00:00
-- url     : https://prove2.me/submissions/6547b2de-d7f6-4f43-9628-36156090f475

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution {F F' : Set E} (hFF' : F ⊆ F') :
    G.simpleGraphOn F ≤ G.simpleGraphOn F' := by
  intro u v h
  exact ⟨h.1, h.2.imp fun e he ↦ ⟨hFF' he.1, he.2⟩⟩
end SquareMaximality.Multigraph.LabeledMultigraph
