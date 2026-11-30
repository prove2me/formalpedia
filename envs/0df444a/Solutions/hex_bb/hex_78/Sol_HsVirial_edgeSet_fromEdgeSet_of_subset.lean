-- Prove2me | solution 1 for HsVirial.edgeSet_fromEdgeSet_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:21:19.931819+00:00
-- url     : https://prove2.me/submissions/c5191c81-ecc5-4b62-aeff-89a55d1c3c7c

import Definitions.hex_31.hex_4c.Def_NBCGraph
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_05.hex_6e.Def_GraphicMatroid

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
omit [Fintype V] [DecidableEq V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : (A : Set (Sym2 V)) ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).edgeSet = (A : Set (Sym2 V)) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  apply Set.Subset.antisymm
  · exact Set.sdiff_subset
  · intro e he
    exact ⟨he, G.not_isDiag_of_mem_edgeSet (hA he)⟩
end HsVirial
