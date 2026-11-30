-- Prove2me | solution 1 for FD1D.TreeSymmetry.policy_hazard_subtreeSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:35:13.61029+00:00
-- url     : https://prove2.me/submissions/f223271f-cfa8-4511-8128-015e45895b4f

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_98.hex_2a.Thm_FD1D_TreeSymmetry_stateAggregate_count_subtreeSwap
import Theorems.hex_2a.hex_f4.Thm_FD1D_TreeSymmetry_policy_hazard_subtreeSwap_zero
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild



set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) {r : ℕ} (hrn : r ≤ n)
    (w : DyadicNode ((d + 1) + r)) :
    HierarchicalPolicy.hazard
        (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
        ((d + 1) + r) (subtreeSwap v r w) =
      HierarchicalPolicy.hazard (stateAggregate x) a
        ((d + 1) + r) w := by
  induction r with
  | zero =>
      exact policy_hazard_subtreeSwap_zero v x a w
  | succ r ih =>
      let z := (childrenEquiv ((d + 1) + r)).symm w
      have hz : childrenEquiv ((d + 1) + r) z = w :=
        (childrenEquiv ((d + 1) + r)).apply_symm_apply w
      rw [← hz]
      rcases z with ⟨u, side⟩
      have hparent := ih (by omega) u
      have hleft :=
        stateAggregate_count_subtreeSwap v x (r := r + 1)
          (by omega) (leftChild u)
      have hright :=
        stateAggregate_count_subtreeSwap v x (r := r + 1)
          (by omega) (rightChild u)
      have hleft' :
          (stateAggregate
              (inventoryPerm (subtreeSwap v n) x)).count
              (((d + 1) + r) + 1)
              (leftChild (subtreeSwap v r u)) =
            (stateAggregate x).count (((d + 1) + r) + 1)
              (leftChild u) := by
        rw [← subtreeSwap_succ_leftChild v u]
        exact hleft
      have hright' :
          (stateAggregate
              (inventoryPerm (subtreeSwap v n) x)).count
              (((d + 1) + r) + 1)
              (rightChild (subtreeSwap v r u)) =
            (stateAggregate x).count (((d + 1) + r) + 1)
              (rightChild u) := by
        rw [← subtreeSwap_succ_rightChild v u]
        exact hright
      fin_cases side
      · change
          HierarchicalPolicy.hazard
              (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
              (((d + 1) + r) + 1)
              (subtreeSwap v (r + 1) (leftChild u)) =
            HierarchicalPolicy.hazard (stateAggregate x) a
              (((d + 1) + r) + 1) (leftChild u)
        rw [subtreeSwap_succ_leftChild,
          HierarchicalPolicy.hazard_leftChild,
          HierarchicalPolicy.hazard_leftChild, hparent]
        rw [hleft', hright']
      · change
          HierarchicalPolicy.hazard
              (stateAggregate (inventoryPerm (subtreeSwap v n) x)) a
              (((d + 1) + r) + 1)
              (subtreeSwap v (r + 1) (rightChild u)) =
            HierarchicalPolicy.hazard (stateAggregate x) a
              (((d + 1) + r) + 1) (rightChild u)
        rw [subtreeSwap_succ_rightChild,
          HierarchicalPolicy.hazard_rightChild,
          HierarchicalPolicy.hazard_rightChild, hparent]
        rw [hleft', hright']
end FD1D.TreeSymmetry
