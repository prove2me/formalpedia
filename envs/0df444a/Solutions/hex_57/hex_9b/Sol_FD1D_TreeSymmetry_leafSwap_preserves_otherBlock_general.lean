-- Prove2me | solution 1 for FD1D.TreeSymmetry.leafSwap_preserves_otherBlock_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:13:16.323829+00:00
-- url     : https://prove2.me/submissions/20ca6fae-109a-4ed8-be25-ddff50c16774

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_43.hex_c1.Thm_FD1D_TreeSymmetry_leafSwapWithGap_preserves_otherBlock

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L : ℕ} (hdL : d < L) (v : DyadicNode d)
    (u : DyadicNode (d + 1))
    (hleft : u ≠ leftChild v) (hright : u ≠ rightChild v)
    (w : DyadicNode L) :
    leafSwap hdL v w ∈ leafBlock (show d + 1 ≤ L by omega) u ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) u :=
  leafSwapWithGap_preserves_otherBlock
    v (L - (d + 1)) (by omega) u hleft hright w
end FD1D.TreeSymmetry
