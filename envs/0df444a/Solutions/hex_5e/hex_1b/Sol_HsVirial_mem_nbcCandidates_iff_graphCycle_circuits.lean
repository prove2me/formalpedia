-- Prove2me | solution 1 for HsVirial.mem_nbcCandidates_iff_graphCycle_circuits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:33.838406+00:00
-- url     : https://prove2.me/submissions/b918a3f6-d0ed-4ac6-8cbc-f1666964a635

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
import Theorems.hex_8a.hex_ce.Thm_HsVirial_isNBCandidate_iff_graphCycle_circuits
attribute [local simp] HsVirial.mem_graphEdgeFinset

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {M : Matroid (Sym2 V)} {A : Finset (Sym2 V)} {e : Sym2 V}
    (hground : M.E = G.edgeSet)
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    e ∈ nbcCandidates M A ↔
      e ∈ graphEdgeFinset G ∧ IsGraphNBCandidate G A e := by
  rw [mem_nbcCandidates, mem_matroidGround, hground, mem_graphEdgeFinset,
    isNBCandidate_iff_graphCycle_circuits hcircuits]
end HsVirial
