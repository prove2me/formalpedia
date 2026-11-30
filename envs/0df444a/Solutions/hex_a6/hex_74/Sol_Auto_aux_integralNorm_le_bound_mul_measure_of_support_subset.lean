-- Prove2me | solution 1 for Auto.aux_integralNorm_le_bound_mul_measure_of_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:21.202764+00:00
-- url     : https://prove2.me/submissions/3c2312df-670d-4090-8ca4-dc30e436a6ae

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    {f : ℝ → ℂ} {s : Set ℝ} (hs : Function.support f ⊆ s)
    (hsfin : volume s < ⊤) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, ‖f x‖) ≤ B * (volume s).toReal := by
  have hzero : ∀ x ∉ s, ‖f x‖ = 0 := by
    intro x hx
    rw [norm_eq_zero]
    apply Function.notMem_support.mp
    intro hfx
    exact hx (hs hfx)
  have hset : (∫ x, ‖f x‖) = ∫ x in s, ‖f x‖ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have hnonneg : 0 ≤ ∫ x in s, ‖f x‖ :=
    integral_nonneg fun x => norm_nonneg (f x)
  calc
    (∫ x, ‖f x‖) = ∫ x in s, ‖f x‖ := hset
    _ = ‖∫ x in s, ‖f x‖‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ B * (volume s).toReal := by
      apply MeasureTheory.norm_setIntegral_le_of_norm_le_const hsfin
      intro x _
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f x))]
      exact hB x
end Auto
