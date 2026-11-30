-- Prove2me | solution 1 for FD1D.TreeSymmetry.leafSwapWithGap_exchanges_leftBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:32:50.322942+00:00
-- url     : https://prove2.me/submissions/ae82f261-88fe-4dc0-a16c-f22c43ffbe4d

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_4f.hex_44.Thm_FD1D_TreeSymmetry_leafSwap_exchanges_leftBlock

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L) (w : DyadicNode L) :
    leafSwapWithGap v r hlevel w ∈
        leafBlock (show d + 1 ≤ L by omega) (rightChild v) ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) (leftChild v) := by
  subst L
  exact leafSwap_exchanges_leftBlock v w
end FD1D.TreeSymmetry
