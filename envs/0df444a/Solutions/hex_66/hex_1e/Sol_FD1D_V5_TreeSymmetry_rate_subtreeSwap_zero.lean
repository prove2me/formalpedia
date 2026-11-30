-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.rate_subtreeSwap_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:16:48.628978+00:00
-- url     : https://prove2.me/submissions/eb00ea20-9032-4d31-80d8-ab36851065dd

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_86.hex_8c.Thm_FD1D_V5_TreeSymmetry_rate_aboveSwap
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_7b.hex_a3.Thm_FD1D_BellmanCertificate_eval3_U
import Theorems.hex_a4.hex_e7.Thm_FD1D_BellmanCertificate_eval3_V
import Theorems.hex_ff.hex_53.Thm_FD1D_BellmanCertificate_eval3_Z
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_34.hex_4a.Thm_FD1D_BellmanCertificate_eval3_fifty
import Theorems.hex_c5.hex_90.Thm_FD1D_BellmanCertificate_eval3_four
import Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
import Theorems.hex_27.hex_74.Thm_FD1D_BellmanCertificate_eval3_one
import Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
import Theorems.hex_d5.hex_66.Thm_FD1D_BellmanCertificate_eval3_seven
import Theorems.hex_c7.hex_08.Thm_FD1D_BellmanCertificate_eval3_sixHundred
import Theorems.hex_d4.hex_a7.Thm_FD1D_BellmanCertificate_eval3_sub
import Theorems.hex_7e.hex_76.Thm_FD1D_BellmanCertificate_eval3_three
import Theorems.hex_1b.hex_a1.Thm_FD1D_BellmanCertificate_eval3_twelve
import Theorems.hex_16.hex_4e.Thm_FD1D_BellmanCertificate_eval3_twentyFive
import Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
import Theorems.hex_99.hex_fb.Thm_FD1D_BellmanCertificate_eval3_zero
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_e4.hex_93.Thm_FD1D_TreeSymmetry_inventoryPerm_singleton
import Theorems.hex_13.hex_94.Thm_FD1D_TreeSymmetry_permuteLaw_mass
import Theorems.hex_98.hex_2a.Thm_FD1D_TreeSymmetry_stateAggregate_count_subtreeSwap
import Theorems.hex_16.hex_68.Thm_FD1D_TreeSymmetry_stateAggregate_eq_aggregatedInventory
import Theorems.hex_e9.hex_4a.Thm_FD1D_TreeSymmetry_subtreeSwap_zero_of_ne
import Theorems.hex_4d.hex_1f.Thm_FD1D_V5_Dynamics_deletionRule_prob
import Theorems.hex_ba.hex_cb.Thm_FD1D_V5_Dynamics_kernel_apply
import Theorems.hex_af.hex_14.Thm_FD1D_V5_LocalPolicy_rateLeft_swap
import Theorems.hex_35.hex_12.Thm_FD1D_V5_LocalPolicy_rateRight_swap
import Theorems.hex_82.hex_59.Thm_FD1D_V5_TreePolicy_intervalMass_leftChild
import Theorems.hex_4f.hex_27.Thm_FD1D_V5_TreePolicy_intervalMass_rightChild
import Theorems.hex_7e.hex_84.Thm_FD1D_V5_TreePolicy_intervalMass_root
import Theorems.hex_02.hex_30.Thm_FD1D_V5_TreePolicy_rate_leftChild
import Theorems.hex_d7.hex_d3.Thm_FD1D_V5_TreePolicy_rate_rightChild
import Theorems.hex_94.hex_10.Thm_FD1D_V5_TreePolicy_rate_root
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_pow
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_pow
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval3_U
attribute [local simp] FD1D.BellmanCertificate.eval3_V
attribute [local simp] FD1D.BellmanCertificate.eval3_Z
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_fifty
attribute [local simp] FD1D.BellmanCertificate.eval3_four
attribute [local simp] FD1D.BellmanCertificate.eval3_mul
attribute [local simp] FD1D.BellmanCertificate.eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_one
attribute [local simp] FD1D.BellmanCertificate.eval3_pow
attribute [local simp] FD1D.BellmanCertificate.eval3_seven
attribute [local simp] FD1D.BellmanCertificate.eval3_sixHundred
attribute [local simp] FD1D.BellmanCertificate.eval3_sub
attribute [local simp] FD1D.BellmanCertificate.eval3_three
attribute [local simp] FD1D.BellmanCertificate.eval3_twelve
attribute [local simp] FD1D.BellmanCertificate.eval3_twentyFive
attribute [local simp] FD1D.BellmanCertificate.eval3_two
attribute [local simp] FD1D.BellmanCertificate.eval3_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_false
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_true
attribute [local simp] FD1D.HierarchicalDynamics.kernel_apply
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.TreeSymmetry.inventoryPerm_singleton
attribute [local simp] FD1D.TreeSymmetry.permuteLaw_mass
attribute [local simp] FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
attribute [local simp] FD1D.V5.Dynamics.deletionRule_prob
attribute [local simp] FD1D.V5.Dynamics.kernel_apply
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_leftChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_rightChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_root
attribute [local simp] FD1D.V5.TreePolicy.rate_leftChild
attribute [local simp] FD1D.V5.TreePolicy.rate_rightChild
attribute [local simp] FD1D.V5.TreePolicy.rate_root
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.weightedLevel_zero


section
namespace FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
private theorem aggregate_count_subtreeSwap
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    {r : ℕ} (hrn : r ≤ n) (w : DyadicNode ((d + 1) + r)) :
    (Dynamics.aggregatedInventory
        (inventoryPerm (subtreeSwap v n) x)).count
        ((d + 1) + r) (subtreeSwap v r w) =
      (Dynamics.aggregatedInventory x).count ((d + 1) + r) w := by
  simpa only [← FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory] using
    FD1D.TreeSymmetry.stateAggregate_count_subtreeSwap v x hrn w
end
end FD1D.V5.TreeSymmetry
end

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (a : ℝ) (w : DyadicNode (d + 1)) :
    TreePolicy.rate
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a
        (d + 1) (subtreeSwap v 0 w) =
      TreePolicy.rate (Dynamics.aggregatedInventory x) a (d + 1) w := by
  let I' :=
    Dynamics.aggregatedInventory
      (inventoryPerm (subtreeSwap v n) x)
  let I := Dynamics.aggregatedInventory x
  let z := (childrenEquiv d).symm w
  have hz : childrenEquiv d z = w :=
    (childrenEquiv d).apply_symm_apply w
  rw [← hz]
  rcases z with ⟨u, side⟩
  have hparent :
      TreePolicy.rate I' a d u = TreePolicy.rate I a d u := by
    exact rate_aboveSwap v x a (le_refl d) u
  by_cases huv : u = v
  · subst u
    have hleft :=
      aggregate_count_subtreeSwap v x (r := 0) (by omega)
        (leftChild v)
    have hright :=
      aggregate_count_subtreeSwap v x (r := 0) (by omega)
        (rightChild v)
    have hleft' :
        I'.count (d + 1) (rightChild v) =
          I.count (d + 1) (leftChild v) := by
      simpa [I', I] using hleft
    have hright' :
        I'.count (d + 1) (leftChild v) =
          I.count (d + 1) (rightChild v) := by
      simpa [I', I] using hright
    fin_cases side
    · change
        TreePolicy.rate I' a (d + 1)
            (subtreeSwap v 0 (leftChild v)) =
          TreePolicy.rate I a (d + 1) (leftChild v)
      rw [subtreeSwap_zero_left]
      rw [TreePolicy.rate_rightChild, TreePolicy.rate_leftChild,
        hparent, hleft', hright']
      exact rateRight_swap a (TreePolicy.intervalMass d v)
        (TreePolicy.rate I a d v)
        (I.count (d + 1) (leftChild v))
        (I.count (d + 1) (rightChild v))
    · change
        TreePolicy.rate I' a (d + 1)
            (subtreeSwap v 0 (rightChild v)) =
          TreePolicy.rate I a (d + 1) (rightChild v)
      rw [subtreeSwap_zero_right]
      rw [TreePolicy.rate_leftChild, TreePolicy.rate_rightChild,
        hparent, hleft', hright']
      exact rateLeft_swap a (TreePolicy.intervalMass d v)
        (TreePolicy.rate I a d v)
        (I.count (d + 1) (leftChild v))
        (I.count (d + 1) (rightChild v))
  · have hll : leftChild u ≠ leftChild v := by
      intro h
      apply huv
      simpa using congrArg parent h
    have hlr : leftChild u ≠ rightChild v := by
      intro h
      apply huv
      simpa using congrArg parent h
    have hrl : rightChild u ≠ leftChild v := by
      intro h
      apply huv
      simpa using congrArg parent h
    have hrr : rightChild u ≠ rightChild v := by
      intro h
      apply huv
      simpa using congrArg parent h
    have hleft :=
      aggregate_count_subtreeSwap v x (r := 0) (by omega)
        (leftChild u)
    have hright :=
      aggregate_count_subtreeSwap v x (r := 0) (by omega)
        (rightChild u)
    rw [subtreeSwap_zero_of_ne v hll hlr] at hleft
    rw [subtreeSwap_zero_of_ne v hrl hrr] at hright
    have hleft' :
        I'.count (d + 1) (leftChild u) =
          I.count (d + 1) (leftChild u) := by
      simpa [I', I] using hleft
    have hright' :
        I'.count (d + 1) (rightChild u) =
          I.count (d + 1) (rightChild u) := by
      simpa [I', I] using hright
    fin_cases side
    · change
        TreePolicy.rate I' a (d + 1)
            (subtreeSwap v 0 (leftChild u)) =
          TreePolicy.rate I a (d + 1) (leftChild u)
      rw [subtreeSwap_zero_of_ne v hll hlr,
        TreePolicy.rate_leftChild, TreePolicy.rate_leftChild,
        hparent, hleft', hright']
    · change
        TreePolicy.rate I' a (d + 1)
            (subtreeSwap v 0 (rightChild u)) =
          TreePolicy.rate I a (d + 1) (rightChild u)
      rw [subtreeSwap_zero_of_ne v hrl hrr,
        TreePolicy.rate_rightChild, TreePolicy.rate_rightChild,
        hparent, hleft', hright']
end FD1D.V5.TreeSymmetry
