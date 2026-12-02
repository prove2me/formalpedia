-- Prove2me | solution 1 for FiniteGraphFreeGroup.continuous_graphCoverRealizationProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:06:03.546156+00:00
-- url     : https://prove2.me/submissions/38c6f564-fd74-494b-b945-88a51aecd63f

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_d9.hex_b3.Thm_FiniteGraphFreeGroup_continuous_graphRealizationMap


set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] (root : V) :
    Continuous (graphCoverRealizationProjection root) :=
  continuous_graphRealizationMap (graphCoverProjection root)
end FiniteGraphFreeGroup
