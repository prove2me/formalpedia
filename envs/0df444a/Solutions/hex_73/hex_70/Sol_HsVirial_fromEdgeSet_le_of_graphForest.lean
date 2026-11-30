-- Prove2me | solution 1 for HsVirial.fromEdgeSet_le_of_graphForest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:22:18.356133+00:00
-- url     : https://prove2.me/submissions/5d700bbb-b2d7-4c34-aed1-a294db1bde7a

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
    (hA : IsGraphForest G A) :
    SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤ G := by
  apply (SimpleGraph.fromEdgeSet_le G).mpr
  intro e he
  exact hA.1 he.1
end HsVirial
