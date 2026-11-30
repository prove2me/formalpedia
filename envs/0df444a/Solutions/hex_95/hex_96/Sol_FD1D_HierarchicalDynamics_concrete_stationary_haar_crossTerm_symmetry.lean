-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.concrete_stationary_haar_crossTerm_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:36:48.379216+00:00
-- url     : https://prove2.me/submissions/5dba355e-c147-4343-a575-4520ec0d1840

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Theorems.hex_ad.hex_eb.Thm_FD1D_HierarchicalDynamics_concrete_haar_crossTerm_symmetry_of_swapInvariant
import Theorems.hex_5a.hex_3c.Thm_FD1D_TreeSymmetry_concrete_stationary_lawInvariant


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    {L m : ℕ} (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hirr : (kernel (L := L) (m := m) a ha hm).Irreducible)
    (hstationary : (kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun x =>
          stateHaarCoefficient a x i * stateHaarCoefficient a x j) := by
  apply concrete_haar_crossTerm_symmetry_of_swapInvariant a ha μ
  intro d v
  exact TreeSymmetry.concrete_stationary_lawInvariant
    d.isLt v a ha hm hirr hstationary
end FD1D.HierarchicalDynamics
