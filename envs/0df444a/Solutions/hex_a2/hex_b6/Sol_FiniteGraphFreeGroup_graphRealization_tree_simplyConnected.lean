-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealization_tree_simplyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:57.585278+00:00
-- url     : https://prove2.me/submissions/da142436-a579-41dd-a79a-1233afd66739

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Combinatorics.Quiver.Arborescence
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_82.hex_0a.Def_FiniteGraphFreeGroup_TreeContraction

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V] [Quiver.Arborescence V]
namespace FiniteGraphFreeGroup
theorem _root_.solution :
    SimplyConnectedSpace (graphRealization V) := by
  infer_instance
end FiniteGraphFreeGroup
