-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_imbalance_strictAncestor_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:51:38.866064+00:00
-- url     : https://prove2.me/submissions/d506ed64-3144-43fa-a0b4-d6e1cbc85530

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_65.hex_cb.Thm_FD1D_TreeSymmetry_policy_imbalance_strictAncestorWithGap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    HierarchicalPolicy.imbalance
        (stateAggregate (inventorySwap hdL v x)) a k w =
      HierarchicalPolicy.imbalance (stateAggregate x) a k w :=
  policy_imbalance_strictAncestorWithGap
    v (L - (d + 1)) (by omega) x a hkd w
end FD1D.TreeSymmetry
