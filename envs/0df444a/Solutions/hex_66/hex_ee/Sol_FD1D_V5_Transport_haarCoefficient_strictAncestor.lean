-- Prove2me | solution 1 for FD1D.V5.Transport.haarCoefficient_strictAncestor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:43:24.944427+00:00
-- url     : https://prove2.me/submissions/261a6948-d190-4ed7-8a39-aba8cd08fcdd

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_22.hex_e7.Thm_FD1D_V5_TreeSymmetry_imbalance_strictAncestor_general


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (i j : CompleteHaarNode L)
    (hji : j.1.val < i.1.val)
    (x : InventoryState (DyadicNode L) m) :
    stateHaarCoefficient a
        (FD1D.TreeSymmetry.inventorySwap i.1.isLt i.2 x) j =
      stateHaarCoefficient a x j := by
  exact V5.TreeSymmetry.imbalance_strictAncestor_general
    i.1.isLt i.2 x a hji j.2
end FD1D.V5.Transport
