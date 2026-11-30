-- Prove2me | solution 1 for HsVirial.mem_graphEdgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:16:45.961333+00:00
-- url     : https://prove2.me/submissions/f15afc09-5c5c-402e-bed6-fbc5b65776d1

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
omit [DecidableEq V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdgeFinset G ↔ e ∈ G.edgeSet := by
  classical
  simp [graphEdgeFinset]
end HsVirial
