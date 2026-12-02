-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverPreMap_vertex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:05:26.235748+00:00
-- url     : https://prove2.me/submissions/651754ee-a59b-456d-a053-d90c28ae4da2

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
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    (root : V) (x : graphCoverVertex root) :
    graphRealizationPreMap (graphCoverProjection root)
        (Sum.inl (graphDiscreteVertex x)) =
      Sum.inl (graphDiscreteVertex x.1) := rfl
end FiniteGraphFreeGroup
