-- Prove2me | solution 1 for HsVirial.graphNBCandidate_mem_ground
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:14.74655+00:00
-- url     : https://prove2.me/submissions/4a9f30e4-21d6-446a-b30a-b027d895a4b1

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_22.hex_6a.Thm_HsVirial_IsGraphCycle_subset_ground
import Theorems.hex_6e.hex_a7.Thm_HsVirial_IsGraphBrokenCircuit_subset_ground

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {A : Finset (Sym2 V)} {e : Sym2 V}
    (h : IsGraphNBCandidate G A e) : e ∈ graphEdgeFinset G := by
  rcases h with ⟨C, hC, heC, _, _⟩
  exact hC.subset_ground heC
end HsVirial
