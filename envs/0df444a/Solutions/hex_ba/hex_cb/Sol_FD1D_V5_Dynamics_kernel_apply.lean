-- Prove2me | solution 1 for FD1D.V5.Dynamics.kernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:35:06.901913+00:00
-- url     : https://prove2.me/submissions/30349a22-56ca-4b20-a5af-bf9e11bb10c5

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x y : InventoryState (DyadicNode L) m) :
    kernel a ha hm x y =
      ∑ deleted, ∑ arrived,
        if InventoryState.move x deleted arrived = y then
          TreePolicy.deletionMass
              (aggregatedInventory x) a L deleted *
            (1 / Fintype.card (DyadicNode L) : ℝ)
        else 0 :=
  rfl
end FD1D.V5.Dynamics
