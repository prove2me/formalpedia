-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationQuiverPath_is_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:11:26.614629+00:00
-- url     : https://prove2.me/submissions/d8e53f0c-b84e-4256-af75-3a99ba574a98

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Definitions.hex_82.hex_0a.Def_FiniteGraphFreeGroup_TreeContraction
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
import Definitions.hex_34.hex_eb.Def_FiniteGraphFreeGroup_TopologicalComparison
import Theorems.hex_7e.hex_cf.Thm_FiniteGraphFreeGroup_continuous_graphCoverRealizationProjection


set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
open ContinuousMap
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]
variable {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
namespace FiniteGraphFreeGroup
theorem _root_.solution
    (root : V) {a b : graphCoverVertex root}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    (@graphRealizationQuiverPath (graphCoverVertex root)
      (graphCoverQuiver root) a b p).map
        (continuous_graphCoverRealizationProjection root) =
      @graphRealizationQuiverPath V (inferInstance : Quiver V) _ _
        ((graphCoverProjection root).symmetrify.mapPath p) := by
  exact graphCoverRealizationQuiverPath_map root p
end FiniteGraphFreeGroup
