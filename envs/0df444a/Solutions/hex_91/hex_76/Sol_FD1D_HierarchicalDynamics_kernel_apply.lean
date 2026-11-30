-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.kernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:13:17.159327+00:00
-- url     : https://prove2.me/submissions/11099494-b434-426f-b324-064e24821af4

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x y : InventoryState (DyadicNode L) m) :
    kernel a ha hm x y =
      ∑ deleted, ∑ arrived,
        if InventoryState.move x deleted arrived = y then
          HierarchicalPolicy.deletionMass
              (aggregatedInventory x) a L deleted *
            (1 / Fintype.card (DyadicNode L) : ℝ)
        else 0 :=
  rfl
end FD1D.HierarchicalDynamics
