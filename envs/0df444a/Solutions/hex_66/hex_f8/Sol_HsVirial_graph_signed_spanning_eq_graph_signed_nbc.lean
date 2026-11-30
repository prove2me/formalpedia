-- Prove2me | solution 1 for HsVirial.graph_signed_spanning_eq_graph_signed_nbc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:45.346741+00:00
-- url     : https://prove2.me/submissions/481a140b-fadd-4962-9cf2-ea4de5dd2064

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_65.hex_7d.Thm_HsVirial_spanningSubsets_eq_graphSpanningSubsets
import Theorems.hex_35.hex_d9.Thm_HsVirial_nbcBaseSubsets_eq_graphNBCSpanningSubsets
import Theorems.hex_a6.hex_2e.Thm_HsVirial_signed_spanning_eq_signed_nbc


set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {M : Matroid (Sym2 V)}
    (hground : M.E = G.edgeSet)
    (hspanning : ∀ (A : Finset (Sym2 V)),
      A ⊆ graphEdgeFinset G →
        (M.Spanning (A : Set (Sym2 V)) ↔ IsGraphSpanning G A))
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    (∑ A ∈ graphSpanningSubsets G, matroidParitySign A.card) =
      ∑ A ∈ graphNBCSpanningSubsets G, matroidParitySign A.card := by
  rw [← spanningSubsets_eq_graphSpanningSubsets hground hspanning]
  rw [← nbcBaseSubsets_eq_graphNBCSpanningSubsets hground hspanning hcircuits]
  exact signed_spanning_eq_signed_nbc M
end HsVirial
