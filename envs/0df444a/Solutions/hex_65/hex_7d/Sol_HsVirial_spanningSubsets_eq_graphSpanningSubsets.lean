-- Prove2me | solution 1 for HsVirial.spanningSubsets_eq_graphSpanningSubsets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:58.286025+00:00
-- url     : https://prove2.me/submissions/9dac462b-61cf-4172-b763-7c854e031838

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b4.hex_03.Thm_HsVirial_graph_spanning_finset_eq_matroid_ground
attribute [local simp] HsVirial.mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local norm_cast] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.mem_cycleEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {M : Matroid (Sym2 V)}
    (hground : M.E = G.edgeSet)
    (hspanning : ∀ (A : Finset (Sym2 V)),
      A ⊆ graphEdgeFinset G →
        (M.Spanning (A : Set (Sym2 V)) ↔ IsGraphSpanning G A)) :
    spanningSubsets M = graphSpanningSubsets G := by
  classical
  have hground_finset : matroidGround M = graphEdgeFinset G :=
    graph_spanning_finset_eq_matroid_ground hground
  ext A
  simp only [spanningSubsets, graphSpanningSubsets, Finset.mem_filter,
    Finset.mem_powerset]
  rw [hground_finset]
  constructor
  · rintro ⟨hA, hspan⟩
    have hiff := hspanning A hA
    exact ⟨hA, hiff.mp hspan⟩
  · rintro ⟨hA, hspan⟩
    have hiff := hspanning A hA
    exact ⟨hA, hiff.mpr hspan⟩
end HsVirial
