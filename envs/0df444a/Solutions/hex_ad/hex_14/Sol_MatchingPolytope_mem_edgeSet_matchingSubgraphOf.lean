-- Prove2me | solution 1 for MatchingPolytope.mem_edgeSet_matchingSubgraphOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T23:32:44.741509+00:00
-- url     : https://prove2.me/submissions/768812ba-cd15-46d0-8e98-f6a3e8e680b6

module
public import Definitions.hex_dc.hex_d0.Def_MatchingPolytope_PerfectMatchingPolytope
public import Definitions.hex_f0.hex_19.Def_MatchingPolytope_Matching
public import Theorems.hex_03.hex_4e.Thm_MatchingPolytope_Multi_exists_pair


set_option autoImplicit true
@[expose] public section
public section
open MatchingPolytope
open Finset Multi
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {V : Type*} (G : SimpleGraph V)
namespace MatchingPolytope
theorem _root_.solution {M : Finset G.edgeSet} {e : G.edgeSet} :
    (e : Sym2 V) ∈ (matchingSubgraphOf G M).edgeSet ↔ e ∈ M := by
  obtain ⟨a, b, hab⟩ := exists_pair (e : Sym2 V)
  rw [hab, SimpleGraph.Subgraph.mem_edgeSet]
  constructor
  · rintro ⟨e', he', h⟩
    have : e' = e := Subtype.ext (h.trans hab.symm)
    exact this ▸ he'
  · intro he
    exact ⟨e, he, hab⟩
end MatchingPolytope
