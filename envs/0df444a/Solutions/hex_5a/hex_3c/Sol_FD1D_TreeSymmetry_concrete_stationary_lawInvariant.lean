-- Prove2me | solution 1 for FD1D.TreeSymmetry.concrete_stationary_lawInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:19:02.818635+00:00
-- url     : https://prove2.me/submissions/a0fa0742-c5cd-45b8-abac-0a1331c3cd19

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_26.hex_77.Thm_FD1D_TreeSymmetry_concrete_kernel_equivariant
import Theorems.hex_b6.hex_e8.Thm_FD1D_TreeSymmetry_stationary_lawInvariant_of_irreducible

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    {μ : FiniteLaw (InventoryState (DyadicNode L) m)}
    (hirr :
      (HierarchicalDynamics.kernel (L := L) (m := m) a ha hm).Irreducible)
    (hμ :
      (HierarchicalDynamics.kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    FiniteKernel.LawInvariant μ (inventorySwap hdL v) :=
  stationary_lawInvariant_of_irreducible hirr
    (concrete_kernel_equivariant hdL v a ha hm) hμ
end FD1D.TreeSymmetry
