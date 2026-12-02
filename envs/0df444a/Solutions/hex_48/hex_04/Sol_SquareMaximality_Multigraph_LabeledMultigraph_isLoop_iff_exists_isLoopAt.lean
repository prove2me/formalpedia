-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.isLoop_iff_exists_isLoopAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:58.256079+00:00
-- url     : https://prove2.me/submissions/f8174790-725e-48a1-bf35-2c02af5f3da1

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (e : E) : G.IsLoop e ↔ ∃ v, G.IsLoopAt e v := by
  constructor
  · intro h
    refine ⟨(G.ends e).diagElem h, ?_⟩
    change G.ends e = s((G.ends e).diagElem h, (G.ends e).diagElem h)
    simpa [Sym2.diag] using (Sym2.diag_diagElem h).symm
  · rintro ⟨v, hv⟩
    change (G.ends e).IsDiag
    change G.ends e = s(v, v) at hv
    rw [hv]
    exact Sym2.diag_isDiag v
end SquareMaximality.Multigraph.LabeledMultigraph
