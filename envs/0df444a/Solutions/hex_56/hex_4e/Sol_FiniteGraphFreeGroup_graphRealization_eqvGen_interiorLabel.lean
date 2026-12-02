-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealization_eqvGen_interiorLabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:01.110087+00:00
-- url     : https://prove2.me/submissions/ca3e3b0b-b410-4c82-b194-73981725a281

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_77.hex_e6.Thm_FiniteGraphFreeGroup_graphRealizationGenerator_interiorLabel

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u}
    [Quiver.{u} V] {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    graphRealizationInteriorLabel x = graphRealizationInteriorLabel y := by
  induction h with
  | rel x y h => exact graphRealizationGenerator_interiorLabel h
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz
end FiniteGraphFreeGroup
