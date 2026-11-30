-- Prove2me | solution 1 for PebblingLean.Hypercube.PaperParameters.normalizedCost_recursiveCostBound_step_of_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T06:12:52.095404+00:00
-- url     : https://prove2.me/submissions/9e348e6c-8783-4960-851e-aeac9eac1b89

module
public import Definitions.hex_fe.hex_01.Def_LeanPool_PebblingLean_UpperBoundLoss
public import Definitions.hex_3c.hex_8b.Def_LeanPool_PebblingLean_LowerBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Definitions.hex_98.hex_48.Def_LeanPool_PebblingLean_UpperBoundParameters
public import Theorems.hex_f7.hex_06.Thm_PebblingLean_Hypercube_PaperParameters_recursiveCostBound_step
public import Theorems.hex_d4.hex_1a.Thm_PebblingLean_Hypercube_PaperParameters_costMultiplier_le_one_add_two_loss
public import Theorems.hex_76.hex_c9.Thm_PebblingLean_Graph_Walk_length_append
public import Theorems.hex_d3.hex_e7.Thm_PebblingLean_Graph_Walk_length_reverse
public import Theorems.hex_b5.hex_29.Thm_PebblingLean_Hypercube_fromDiffSet_empty
public import Theorems.hex_bf.hex_59.Thm_PebblingLean_Hypercube_mem_annulus
public import Theorems.hex_05.hex_90.Thm_PebblingLean_Pebbling_fibersDistribution_apply
public import Theorems.hex_82.hex_e4.Thm_PebblingLean_Pebbling_moveDistribution_apply_from
public import Theorems.hex_1b.hex_dc.Thm_PebblingLean_Pebbling_moveDistribution_apply_of_ne
public import Theorems.hex_86.hex_74.Thm_PebblingLean_Pebbling_moveDistribution_apply_to
public import Theorems.hex_77.hex_4c.Thm_PebblingLean_Pebbling_single_apply_ne
public import Theorems.hex_d2.hex_bb.Thm_PebblingLean_Pebbling_single_apply_self
public import Theorems.hex_5a.hex_28.Thm_PebblingLean_Pebbling_size_single
public import Theorems.hex_a6.hex_3a.Thm_PebblingLean_Pebbling_size_zero
public import Theorems.hex_14.hex_17.Thm_PebblingLean_Pebbling_sliceDistribution_apply_off
public import Theorems.hex_bc.hex_bb.Thm_PebblingLean_Pebbling_sliceDistribution_apply_on
public import Theorems.hex_0f.hex_d3.Thm_PebblingLean_Pebbling_twoPoint_apply_left
public import Theorems.hex_4a.hex_84.Thm_PebblingLean_Pebbling_twoPoint_apply_ne
public import Theorems.hex_a2.hex_b5.Thm_PebblingLean_Pebbling_twoPoint_apply_right
public import Theorems.hex_94.hex_71.Thm_PebblingLean_Pebbling_weight_zero
attribute [local simp] PebblingLean.Graph.Walk.length_append
attribute [local simp] PebblingLean.Graph.Walk.length_reverse
attribute [local simp] PebblingLean.Hypercube.fromDiffSet_empty
attribute [local simp] PebblingLean.Hypercube.mem_annulus
attribute [local simp] PebblingLean.Pebbling.fibersDistribution_apply
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_from
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_of_ne
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_to
attribute [local simp] PebblingLean.Pebbling.single_apply_ne
attribute [local simp] PebblingLean.Pebbling.single_apply_self
attribute [local simp] PebblingLean.Pebbling.size_single
attribute [local simp] PebblingLean.Pebbling.size_zero
attribute [local simp] PebblingLean.Pebbling.sliceDistribution_apply_off
attribute [local simp] PebblingLean.Pebbling.sliceDistribution_apply_on
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_left
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_ne
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_right
attribute [local simp] PebblingLean.Pebbling.weight_zero



set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open PebblingLean.Hypercube.PaperParameters
namespace PebblingLean.Hypercube.PaperParameters
theorem _root_.solution
    {K : ℝ} {n0 n : ℕ}
    (hn : n0 ≤ n) (hsmall : splitM K n < n)
    (hslack : 1 ≤ loss n * (((4 : ℝ) / 3) ^ splitA K n)) :
    normalizedCost (recursiveCostBound K n0) n ≤
      (1 + 2 * loss n) *
        normalizedCost (recursiveCostBound K n0) (splitM K n) := by
  unfold normalizedCost
  have hbase_pos : 0 < ((4 : ℝ) / 3) := by norm_num
  have hpow_n_pos : 0 < (((4 : ℝ) / 3) ^ n) := pow_pos hbase_pos n
  have hsplit : splitA K n + splitM K n = n := by
    unfold splitA
    exact Nat.sub_add_cancel (le_of_lt hsmall)
  have hpow_split : (((4 : ℝ) / 3) ^ n) =
      (((4 : ℝ) / 3) ^ splitA K n) *
        (((4 : ℝ) / 3) ^ splitM K n) := by
    rw [← pow_add, hsplit]
  have hmult := costMultiplier_le_one_add_two_loss (K := K) (n := n) hslack
  have hcost :
      (recursiveCostBound K n0 n : ℝ) ≤
        ((1 + 2 * loss n) * (((4 : ℝ) / 3) ^ splitA K n)) *
          (recursiveCostBound K n0 (splitM K n) : ℝ) := by
    rw [recursiveCostBound_step hn hsmall]
    have hprev_nonneg : 0 ≤ (recursiveCostBound K n0 (splitM K n) : ℝ) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hmult hprev_nonneg
    simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hdiv := div_le_div_of_nonneg_right hcost hpow_n_pos.le
  calc
    (recursiveCostBound K n0 n : ℝ) / (((4 : ℝ) / 3) ^ n)
        ≤ (((1 + 2 * loss n) * (((4 : ℝ) / 3) ^ splitA K n)) *
          (recursiveCostBound K n0 (splitM K n) : ℝ)) /
            (((4 : ℝ) / 3) ^ n) := hdiv
    _ = (1 + 2 * loss n) *
          ((recursiveCostBound K n0 (splitM K n) : ℝ) /
            (((4 : ℝ) / 3) ^ splitM K n)) := by
          rw [hpow_split]
          field_simp [pow_ne_zero _ hbase_pos.ne']
end PebblingLean.Hypercube.PaperParameters
