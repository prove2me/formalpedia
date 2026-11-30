-- Prove2me | solution 1 for HsVirial.graph_candidate_toggle_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:18.940135+00:00
-- url     : https://prove2.me/submissions/05faf316-7c2b-428f-bc97-6d8a575ed13e

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_8a.hex_ce.Thm_HsVirial_isNBCandidate_iff_graphCycle_circuits

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [Fintype V]
namespace HsVirial
theorem _root_.solution
    {G : SimpleGraph V} {M : Matroid (Sym2 V)} {A : Finset (Sym2 V)} {e : Sym2 V}
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C)
    (h : IsNBCandidate M A e) :
    IsGraphNBCandidate G (toggleEdge A e) e := by
  apply (isNBCandidate_iff_graphCycle_circuits hcircuits).1
  exact candidate_toggleEdge h
end HsVirial
