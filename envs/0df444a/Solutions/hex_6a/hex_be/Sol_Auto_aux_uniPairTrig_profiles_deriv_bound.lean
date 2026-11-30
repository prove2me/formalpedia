-- Prove2me | solution 1 for Auto.aux_uniPairTrig.profiles_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:04:56.727564+00:00
-- url     : https://prove2.me/submissions/76ae81f8-47d8-459a-8368-ab416ba30cbb

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_03.hex_89.Thm_Auto_aux_uniPairTrig_comp_deriv_bound_one
public import Theorems.hex_a2.hex_39.Thm_Auto_aux_uniPairTrig_comp_deriv_bound_two
public import Theorems.hex_27.hex_36.Thm_Auto_aux_uniPairTrig_comp_deriv_bound_three

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution {H : ℝ → ℝ} (hH : ContDiff ℝ 3 H)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8)
    (hH2 : ∀ x, ‖iteratedDeriv 2 H x‖ ≤ 128)
    (hH3 : ∀ x, ‖iteratedDeriv 3 H x‖ ≤ 4096) (x : ℝ) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ‖iteratedDeriv m (A H) x‖ ≤ 2 ^ 15) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ‖iteratedDeriv m (B H) x‖ ≤ 2 ^ 15) := by
  have hcos : ∀ q : ℕ, q ≤ 3 → ∀ y : ℝ, ‖iteratedDeriv q Real.cos y‖ ≤ 1 := by
    intro q _ y
    rw [Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one q y
  have hsin : ∀ q : ℕ, q ≤ 3 → ∀ y : ℝ, ‖iteratedDeriv q Real.sin y‖ ≤ 1 := by
    intro q _ y
    rw [Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_sin_le_one q y
  have hcos2 : ContDiff ℝ 2 Real.cos := Real.contDiff_cos
  have hcos3 : ContDiff ℝ 3 Real.cos := Real.contDiff_cos
  have hsin2 : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
  have hsin3 : ContDiff ℝ 3 Real.sin := Real.contDiff_sin
  constructor
  · intro m _ hm3
    interval_cases m
    · simpa only [A] using
        (comp_deriv_bound_one Real.cos H Real.differentiable_cos
          (hH.of_le (by norm_num))
          (fun y => by
            simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hcos 1 (by norm_num) y)
          hH1 x).trans (by norm_num)
    · simpa only [A] using
        (comp_deriv_bound_two Real.cos H hcos2
          (hH.of_le (by norm_num))
          (fun q hq y => hcos q (le_trans hq (by norm_num)) y)
          hH1 hH2 x).trans (by norm_num)
    · simpa only [A] using
        (comp_deriv_bound_three Real.cos H hcos3 hH hcos hH1 hH2 hH3 x).trans (by norm_num)
  · intro m hm _
    have hsin1 : ∀ y : ℝ, ‖deriv Real.sin y‖ ≤ 1 := fun y => by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hsin 1 (by norm_num) y
    have hbound : ‖iteratedDeriv m (Real.sin ∘ u H) x‖ ≤ 2 ^ 15 := by
      interval_cases m
      · exact (comp_deriv_bound_one Real.sin H Real.differentiable_sin
          (hH.of_le (by norm_num)) hsin1 hH1 x).trans (by norm_num)
      · exact (comp_deriv_bound_two Real.sin H hsin2
          (hH.of_le (by norm_num)) (fun q hq y => hsin q (le_trans hq (by norm_num)) y)
          hH1 hH2 x).trans (by norm_num)
      · exact (comp_deriv_bound_three Real.sin H hsin3 hH hsin hH1 hH2 hH3 x).trans (by norm_num)
    rw [show B H = fun y => 1 - (Real.sin ∘ u H) y by rfl,
      iteratedDeriv_const_sub hm 1, iteratedDeriv_neg, norm_neg]
    exact hbound
end Auto.aux_uniPairTrig
