-- Prove2me | solution 1 for PebblingLean.Hypercube.PaperParameters.bernstein_width_log_budget_of_core_budget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T06:10:29.472726+00:00
-- url     : https://prove2.me/submissions/7c7c79b9-a87f-4624-8282-a7f71d91d270

module
public import Definitions.hex_fe.hex_01.Def_LeanPool_PebblingLean_UpperBoundLoss
public import Definitions.hex_3c.hex_8b.Def_LeanPool_PebblingLean_LowerBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Definitions.hex_98.hex_48.Def_LeanPool_PebblingLean_UpperBoundParameters
public import Theorems.hex_37.hex_eb.Thm_PebblingLean_Hypercube_PaperParameters_annulusWidth_real_le_core_add_one_of_A_nonneg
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
theorem _root_.solution {A K : ℝ} {n : ℕ}
    (hA : 0 ≤ A)
    (hcoreBudget :
      Real.log 128 + (2 * (annulusWidthCore A K n + 1)) * Real.log 2 +
          Real.log ((((splitA K n + 1 : ℕ) : ℝ) * Real.log 2)) ≤
        -4 * Real.log (n : ℝ) +
          ((splitM K n / 5 : ℕ) : ℝ) * Real.log 2) :
    Real.log 128 + ((2 * annulusWidth A K n : ℕ) : ℝ) * Real.log 2 +
        Real.log ((((splitA K n + 1 : ℕ) : ℝ) * Real.log 2)) ≤
      -4 * Real.log (n : ℝ) +
        ((splitM K n / 5 : ℕ) : ℝ) * Real.log 2 := by
  have hlog2_nonneg : 0 ≤ Real.log 2 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hwidth :=
    annulusWidth_real_le_core_add_one_of_A_nonneg
      (A := A) (K := K) (n := n) hA
  have hwidth2 :
      ((2 * annulusWidth A K n : ℕ) : ℝ) ≤
        2 * (annulusWidthCore A K n + 1) := by
    simp_all
  have hwidthLog :
      ((2 * annulusWidth A K n : ℕ) : ℝ) * Real.log 2 ≤
        (2 * (annulusWidthCore A K n + 1)) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hwidth2 hlog2_nonneg
  linarith
end PebblingLean.Hypercube.PaperParameters
