-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.kernel_expected_globalPotentialChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:31:08.733216+00:00
-- url     : https://prove2.me/submissions/1ff00d8a-b439-41e5-9c5a-05dc67cbe76c

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_06.hex_2e.Thm_FD1D_HierarchicalDynamics_kernel_expected_nodePotentialChange

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    ∑ y, kernel a ha hm x y *
        (statePotential a y - statePotential a x) =
      expectedGlobalPotentialChange L a
        (countLabel x) (deletionLabel a x) := by
  have hpoint (y : InventoryState (DyadicNode L) m) :
      statePotential a y - statePotential a x =
        ∑ d ∈ Finset.range L, ∑ v : DyadicNode (d + 1),
          (nodeMass (d + 1) v) ^ 2 *
            (harmonicPotential a
                ((aggregatedInventory y).count (d + 1) v) -
              harmonicPotential a
                ((aggregatedInventory x).count (d + 1) v)) := by
    unfold statePotential globalHarmonicPotential countLabel
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  simp_rw [hpoint, Finset.mul_sum]
  calc
    ∑ y, ∑ d ∈ Finset.range L, ∑ v : DyadicNode (d + 1),
        kernel a ha hm x y *
          ((nodeMass (d + 1) v) ^ 2 *
            (harmonicPotential a
                ((aggregatedInventory y).count (d + 1) v) -
              harmonicPotential a
                ((aggregatedInventory x).count (d + 1) v))) =
        ∑ d ∈ Finset.range L, ∑ v : DyadicNode (d + 1),
          (nodeMass (d + 1) v) ^ 2 *
            (∑ y, kernel a ha hm x y *
              (harmonicPotential a
                  ((aggregatedInventory y).count (d + 1) v) -
                harmonicPotential a
                  ((aggregatedInventory x).count (d + 1) v))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = expectedGlobalPotentialChange L a
          (countLabel x) (deletionLabel a x) := by
      unfold expectedGlobalPotentialChange countLabel deletionLabel
      apply Finset.sum_congr rfl
      intro d hd
      have hdL : d < L := Finset.mem_range.mp hd
      apply Finset.sum_congr rfl
      intro v hv
      rw [kernel_expected_nodePotentialChange a ha hm x
        (show d + 1 ≤ L by omega) v]
end FD1D.HierarchicalDynamics
