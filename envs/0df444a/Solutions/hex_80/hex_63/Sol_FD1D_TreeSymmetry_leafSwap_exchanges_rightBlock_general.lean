-- Prove2me | solution 1 for FD1D.TreeSymmetry.leafSwap_exchanges_rightBlock_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:13:02.855185+00:00
-- url     : https://prove2.me/submissions/20e36956-8b51-4ed1-883b-03eeca98f3f1

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_66.hex_b7.Thm_FD1D_TreeSymmetry_leafSwapWithGap_exchanges_rightBlock

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L : ℕ} (hdL : d < L) (v : DyadicNode d) (w : DyadicNode L) :
    leafSwap hdL v w ∈
        leafBlock (show d + 1 ≤ L by omega) (leftChild v) ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) (rightChild v) :=
  leafSwapWithGap_exchanges_rightBlock
    v (L - (d + 1)) (by omega) w
end FD1D.TreeSymmetry
