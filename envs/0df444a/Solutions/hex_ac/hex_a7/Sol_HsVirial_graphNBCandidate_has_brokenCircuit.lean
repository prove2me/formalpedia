-- Prove2me | solution 1 for HsVirial.graphNBCandidate_has_brokenCircuit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:49.849763+00:00
-- url     : https://prove2.me/submissions/4ac44506-1543-4038-9506-4960b96ee3b9

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [Fintype V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {A : Finset (Sym2 V)}
    {e : Sym2 V} (h : IsGraphNBCandidate G A e) :
    ∃ B : Finset (Sym2 V),
      IsGraphBrokenCircuit G B ∧ (B : Set (Sym2 V)) ⊆ (A : Set (Sym2 V)) := by
  rcases h with ⟨C, hC, heC, hmax, hsub⟩
  refine ⟨C.erase e, ?_, hsub⟩
  exact ⟨C, e, hC, heC, hmax, rfl⟩
end HsVirial
