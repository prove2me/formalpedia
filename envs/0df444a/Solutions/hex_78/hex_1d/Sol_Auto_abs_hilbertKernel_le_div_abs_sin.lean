-- Prove2me | solution 1 for Auto.abs_hilbertKernel_le_div_abs_sin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:07:44.251355+00:00
-- url     : https://prove2.me/submissions/d8bcc812-c7df-4149-8df3-c77a293faf15

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_60.hex_43.Thm_Auto_norm_e
public import Theorems.hex_4d.hex_19.Thm_Auto_hilbertKernel_eq_neg_two_mul_im
public import Theorems.hex_32.hex_55.Thm_Auto_norm_e_sub_one
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) {θ : ℝ} (hθ : Real.sin (π * θ) ≠ 0) :
    |hilbertKernel N θ| ≤ 2 / |Real.sin (π * θ)| := by
  have habs : (0 : ℝ) < |Real.sin (π * θ)| := abs_pos.mpr hθ
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h0 : hilbertKernel 0 θ = 0 := by simp [hilbertKernel]
    rw [h0, abs_zero]
    positivity
  -- write the sum of characters as a geometric sum
  have hz1 : e θ - 1 ≠ 0 := by
    intro h
    have hn := norm_e_sub_one θ
    rw [h, norm_zero] at hn
    exact hθ (abs_eq_zero.mp (by linarith))
  have hzne : e θ ≠ 1 := fun h ↦ hz1 (by rw [h, sub_self])
  have hpow : ∀ n : ℕ, e (n * θ) = e θ ^ n := by
    intro n
    rw [e, e, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : ∑ n ∈ Finset.Ico 1 N, e (n * θ) = (e θ ^ N - e θ ^ 1) / (e θ - 1) := by
    simp only [hpow]
    exact geom_sum_Ico hzne hN
  have hnorm : ‖∑ n ∈ Finset.Ico 1 N, e (n * θ)‖ ≤ 1 / |Real.sin (π * θ)| := by
    have h1 : ‖e θ ^ N - e θ ^ 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_pow, norm_e, one_pow]
      norm_num
    rw [hsum, norm_div, norm_e_sub_one]
    calc ‖e θ ^ N - e θ ^ 1‖ / (2 * |Real.sin (π * θ)|)
        ≤ 2 / (2 * |Real.sin (π * θ)|) := by gcongr
      _ = 1 / |Real.sin (π * θ)| := by field_simp
  calc |hilbertKernel N θ|
      = 2 * |(∑ n ∈ Finset.Ico 1 N, e (n * θ)).im| := by
        rw [hilbertKernel_eq_neg_two_mul_im, abs_mul]
        norm_num
    _ ≤ 2 * ‖∑ n ∈ Finset.Ico 1 N, e (n * θ)‖ := by
        gcongr
        exact Complex.abs_im_le_norm _
    _ ≤ 2 * (1 / |Real.sin (π * θ)|) := by gcongr
    _ = 2 / |Real.sin (π * θ)| := by ring
end Auto
