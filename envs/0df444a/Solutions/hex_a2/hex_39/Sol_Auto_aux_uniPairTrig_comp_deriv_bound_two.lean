-- Prove2me | solution 1 for Auto.aux_uniPairTrig.comp_deriv_bound_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:00:56.839134+00:00
-- url     : https://prove2.me/submissions/43239ba8-a913-4b2f-92d2-8c50f5bd0ced

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_ee.hex_18.Thm_Auto_aux_uniPairTrig_u_contDiff
public import Theorems.hex_24.hex_cb.Thm_Auto_aux_uniPairTrig_u_iteratedDeriv_norm_le
public import Theorems.hex_94.hex_22.Thm_Auto_aux_uniPairTrig_scale_iteratedDeriv_norm_le
public import Theorems.hex_2b.hex_89.Thm_Auto_aux_uniPairTrig_u_deriv_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution (g H : ℝ → ℝ)
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H)
    (hg2 : ∀ q : ℕ, q ≤ 2 → ∀ x, ‖iteratedDeriv q g x‖ ≤ 1)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8)
    (hH2 : ∀ x, ‖iteratedDeriv 2 H x‖ ≤ 128) (x : ℝ) :
    ‖iteratedDeriv 2 (g ∘ u H) x‖ ≤ 9216 / 25 := by
  rw [iteratedDeriv_comp_two (hg.contDiffAt) ((u_contDiff hH).contDiffAt)]
  have hu1 : ‖deriv (u H) x‖ ≤ 64 / 5 := by
    rw [u_deriv_eq (hH.of_le (by norm_num))]
    simpa only [show (8 / 5 : ℝ) * 8 = 64 / 5 by norm_num] using
      scale_iteratedDeriv_norm_le 1 8 hH1 x
  have hu2 : ‖iteratedDeriv 2 (u H) x‖ ≤ 1024 / 5 := by
    simpa only [show (8 / 5 : ℝ) * 128 = 1024 / 5 by norm_num] using
      u_iteratedDeriv_norm_le 2 (by norm_num) 128 hH2 x
  calc
    ‖iteratedDeriv 2 g (u H x) * deriv (u H) x ^ 2 +
        deriv g (u H x) * iteratedDeriv 2 (u H) x‖ ≤
        ‖iteratedDeriv 2 g (u H x)‖ * ‖deriv (u H) x‖ ^ 2 +
          ‖deriv g (u H x)‖ * ‖iteratedDeriv 2 (u H) x‖ := by
      calc
        _ ≤ ‖iteratedDeriv 2 g (u H x) * deriv (u H) x ^ 2‖ +
            ‖deriv g (u H x) * iteratedDeriv 2 (u H) x‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_pow, norm_mul]
    _ ≤ 1 * (64 / 5 : ℝ) ^ 2 + 1 * (1024 / 5 : ℝ) := by
      apply add_le_add
      · calc
          ‖iteratedDeriv 2 g (u H x)‖ * ‖deriv (u H) x‖ ^ 2 ≤
              1 * ‖deriv (u H) x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hg2 2 (by norm_num) _) (sq_nonneg _)
          _ ≤ 1 * (64 / 5 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu1 2) zero_le_one
      · calc
          ‖deriv g (u H x)‖ * ‖iteratedDeriv 2 (u H) x‖ ≤
              1 * ‖iteratedDeriv 2 (u H) x‖ :=
            mul_le_mul_of_nonneg_right
              (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
                hg2 1 (by norm_num) _)
              (norm_nonneg _)
          _ ≤ 1 * (1024 / 5 : ℝ) := mul_le_mul_of_nonneg_left hu2 zero_le_one
    _ = 9216 / 25 := by norm_num
end Auto.aux_uniPairTrig
