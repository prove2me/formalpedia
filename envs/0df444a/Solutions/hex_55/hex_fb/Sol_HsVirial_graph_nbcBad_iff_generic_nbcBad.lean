-- Prove2me | solution 1 for HsVirial.graph_nbcBad_iff_generic_nbcBad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:18.121691+00:00
-- url     : https://prove2.me/submissions/0daa0e73-5994-4fd9-ab66-596e47349041

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_c0.hex_10.Thm_HsVirial_graphNBCandidate_mem_ground
import Theorems.hex_5e.hex_1b.Thm_HsVirial_mem_nbcCandidates_iff_graphCycle_circuits

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {M : Matroid (Sym2 V)} {A : Finset (Sym2 V)}
    (hground : M.E = G.edgeSet)
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    IsNBCBad M A ↔ ∃ e, IsGraphNBCandidate G A e := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, (mem_nbcCandidates_iff_graphCycle_circuits hground hcircuits).mp he |>.2⟩
  · rintro ⟨e, he⟩
    exact ⟨e, (mem_nbcCandidates_iff_graphCycle_circuits hground hcircuits).mpr
      ⟨graphNBCandidate_mem_ground he, he⟩⟩
end HsVirial
