-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealizationMap_quotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:05:21.022631+00:00
-- url     : https://prove2.me/submissions/49d80842-2f43-45ae-8ac3-c26d55dcfcdd

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V W : Type u} [Quiver.{u} V]
    [Quiver.{u} W] (F : V ⥤q W) (x : graphRealizationPre V) :
    graphRealizationMap F (graphRealizationQuotient x) =
      graphRealizationQuotient (graphRealizationPreMap F x) := rfl
end FiniteGraphFreeGroup
