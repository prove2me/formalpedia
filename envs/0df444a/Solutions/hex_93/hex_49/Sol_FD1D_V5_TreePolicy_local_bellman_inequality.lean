-- Prove2me | solution 1 for FD1D.V5.TreePolicy.local_bellman_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:58:51.904041+00:00
-- url     : https://prove2.me/submissions/f836d627-1daa-42a2-964c-5d5b63a1cf77

import Definitions.hex_a0.hex_65.Def_FD1D_V5_LocalBellman
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Theorems.hex_02.hex_30.Thm_FD1D_V5_TreePolicy_rate_leftChild
import Theorems.hex_d7.hex_d3.Thm_FD1D_V5_TreePolicy_rate_rightChild
import Theorems.hex_48.hex_18.Thm_FD1D_V5_TreePolicy_discrepancy_eq_local
import Theorems.hex_16.hex_18.Thm_FD1D_V5_TreePolicy_regularizedMass_eq_local
import Theorems.hex_97.hex_15.Thm_FD1D_V5_TreePolicy_discrepancy_leftChild
import Theorems.hex_9e.hex_d7.Thm_FD1D_V5_TreePolicy_discrepancy_rightChild
import Theorems.hex_27.hex_9c.Thm_FD1D_V5_TreePolicy_regularizedMass_leftChild
import Theorems.hex_32.hex_a2.Thm_FD1D_V5_TreePolicy_regularizedMass_rightChild
import Theorems.hex_9b.hex_f9.Thm_FD1D_V5_TreePolicy_rate_pos
import Theorems.hex_47.hex_b0.Thm_FD1D_V5_TreePolicy_discrepancy_le_half
import Theorems.hex_43.hex_87.Thm_FD1D_V5_TreePolicy_imbalance_eq_local
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_2c.hex_2a.Thm_FD1D_V5_LocalBellman_local_bellman_inequality
import Theorems.hex_28.hex_09.Thm_FD1D_nodeMass_pos
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.weightedLevel_zero


attribute [local simp] FD1D.V5.TreePolicy.rate_leftChild
attribute [local simp] FD1D.V5.TreePolicy.rate_rightChild

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreePolicy
noncomputable section
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreePolicy
theorem _root_.solution
    (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m)
    (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    childAverage
          (fun d v => discrepancy I a d v *
            regularizedMass I a d v) d v +
        childAverage (bellmanValue I a) d v -
        bellmanValue I a d v ≥
      (childAverage (fun d v => rate I a d v ^ 2) d v -
          rate I a d v ^ 2 +
          imbalance I a d v ^ 2 / a ^ 2) / 1000 := by
  let x := I.count (d + 1) (leftChild v)
  let y := I.count (d + 1) (rightChild v)
  have hh := rate_pos I ha hm (by omega) v
  have ht := discrepancy_le_half I ha hm (by omega) v
  rw [discrepancy_eq_local I a d hdL v] at ht
  have hlocal :=
    LocalBellman.local_bellman_inequality ha
      (nodeMass_pos d v) hh ht
  unfold LocalBellman.localResidual LocalBellman.localEnergy at hlocal
  have hdiscL :
      discrepancyLeft a (nodeMass d v) (rate I a d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        discrepancy I a (d + 1) (leftChild v) :=
    (discrepancy_leftChild I a d v).symm
  have hdiscR :
      discrepancyRight a (nodeMass d v) (rate I a d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        discrepancy I a (d + 1) (rightChild v) :=
    (discrepancy_rightChild I a d v).symm
  have hZL :
      regularizedMassLeft a (nodeMass d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        regularizedMass I a (d + 1) (leftChild v) :=
    (regularizedMass_leftChild I a d v).symm
  have hZR :
      regularizedMassRight a (nodeMass d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        regularizedMass I a (d + 1) (rightChild v) :=
    (regularizedMass_rightChild I a d v).symm
  have hrateL :
      rateLeft a (nodeMass d v) (rate I a d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        rate I a (d + 1) (leftChild v) :=
    (rate_leftChild I a d v).symm
  have hrateR :
      rateRight a (nodeMass d v) (rate I a d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        rate I a (d + 1) (rightChild v) :=
    (rate_rightChild I a d v).symm
  have hdiscP :
      LocalPolicy.discrepancy a (nodeMass d v) (rate I a d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        discrepancy I a d v :=
    (discrepancy_eq_local I a d hdL v).symm
  have hZP :
      LocalPolicy.regularizedMass a (nodeMass d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        regularizedMass I a d v :=
    (regularizedMass_eq_local I a d hdL v).symm
  have hb :
      bias a (nodeMass d v) (rate I a d v)
          (I.count (d + 1) (leftChild v))
          (I.count (d + 1) (rightChild v)) =
        imbalance I a d v :=
    (imbalance_eq_local I a d v).symm
  rw [hdiscL, hdiscR, hZL, hZR, hrateL, hrateR,
    hdiscP, hZP, hb] at hlocal
  unfold childAverage bellmanValue
  ring_nf at hlocal ⊢
  exact hlocal
end FD1D.V5.TreePolicy
