-- Prove2me | solution 1 for HsVirial.graphEdgeFinset_fromEdgeSet_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:50.835319+00:00
-- url     : https://prove2.me/submissions/c73c9efd-72e7-4f10-a9c7-6d5502d46de8

import Definitions.hex_31.hex_4c.Def_NBCGraph
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Theorems.hex_3a.hex_89.Thm_HsVirial_graphEdgeFinset_fromEdgeSet

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
omit [DecidableEq V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ G.edgeSet) :
    (graphEdgeFinset (SimpleGraph.fromEdgeSet (A : Set (Sym2 V)))).card = A.card := by
  rw [graphEdgeFinset_fromEdgeSet hA]
end HsVirial
