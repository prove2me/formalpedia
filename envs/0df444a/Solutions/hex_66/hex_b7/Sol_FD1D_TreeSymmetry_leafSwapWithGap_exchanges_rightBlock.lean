-- Prove2me | solution 1 for FD1D.TreeSymmetry.leafSwapWithGap_exchanges_rightBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:33:52.732439+00:00
-- url     : https://prove2.me/submissions/ef5cf72c-de91-4bc5-95bc-a95a425a6f83

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_93.hex_da.Thm_FD1D_TreeSymmetry_leafSwap_exchanges_rightBlock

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
        leafBlock (show d + 1 ≤ L by omega) (leftChild v) ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) (rightChild v) := by
  subst L
  exact leafSwap_exchanges_rightBlock v w
end FD1D.TreeSymmetry
