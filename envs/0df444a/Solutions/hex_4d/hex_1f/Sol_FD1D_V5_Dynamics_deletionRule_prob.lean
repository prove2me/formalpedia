-- Prove2me | solution 1 for FD1D.V5.Dynamics.deletionRule_prob
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:33:04.801097+00:00
-- url     : https://prove2.me/submissions/a25248e2-4104-4e45-b2d4-54a2db4b674b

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
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (deletionRule a ha hm).prob x w =
      TreePolicy.deletionMass (aggregatedInventory x) a L w :=
  rfl
end FD1D.V5.Dynamics
