-- Prove2me | solution 1 for FD1D.TreeSymmetry.concrete_kernel_equivariant_subtreeSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:58:50.672599+00:00
-- url     : https://prove2.me/submissions/3539ed75-0455-4fe8-8014-7cb8e922488b

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_e7.hex_a8.Thm_FD1D_TreeSymmetry_deletionKernel_equivariant
import Theorems.hex_37.hex_8e.Thm_FD1D_TreeSymmetry_concrete_deletionRule_prob_subtreeSwap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (HierarchicalDynamics.kernel
        (L := (d + 1) + n) (m := m) a ha hm).Equivariant
      (inventoryPerm (subtreeSwap v n)) := by
  exact deletionKernel_equivariant
    (HierarchicalDynamics.deletionRule a ha hm)
    (subtreeSwap v n)
    (concrete_deletionRule_prob_subtreeSwap v a ha hm)
end FD1D.TreeSymmetry
