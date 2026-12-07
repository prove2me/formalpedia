-- Prove2me | solution 2 for HsVirial.graphicMatroid_ground
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:08.820155+00:00
-- url     : https://prove2.me/submissions/4fcc02f2-d55a-474b-9e3e-44eb909a679c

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
theorem solution (G : SimpleGraph V) :
    (graphicMatroid G).E = G.edgeSet := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
