-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverPreMap_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:05:26.682771+00:00
-- url     : https://prove2.me/submissions/c25d56cf-d994-4289-9fdd-afd19a982e18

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
    (root : V) (e : Quiver.Total (graphCoverVertex root)) (t : I) :
    graphRealizationPreMap (graphCoverProjection root)
        (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
      Sum.inr ⟨graphDiscreteEdge
        ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩ := rfl
end FiniteGraphFreeGroup
