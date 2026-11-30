-- Prove2me | solution 1 for HsVirial.generic_candidate_toggle_of_graphCycle_circuits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:17.122135+00:00
-- url     : https://prove2.me/submissions/d41d4ab2-3c0e-40c0-a1a1-b67eea13840e

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
import Theorems.hex_0e.hex_f2.Thm_HsVirial_graphNBCandidate_toggleEdge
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
    (h : IsGraphNBCandidate G A e) :
    IsNBCandidate M (toggleEdge A e) e := by
  exact (isNBCandidate_iff_graphCycle_circuits hcircuits).2
    (graphNBCandidate_toggleEdge h)
end HsVirial
