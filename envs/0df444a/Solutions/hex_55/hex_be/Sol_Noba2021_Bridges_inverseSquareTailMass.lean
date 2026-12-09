-- Prove2me | solution 1 for Noba2021.Bridges.inverseSquareTailMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:46:10.311661+00:00
-- url     : https://prove2.me/submissions/634eb41b-7ef0-4061-8e3c-0f075292e483

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (a : ℝ) (ha : 0 < a) :
    ∫⁻ s in Ioi a, ENNReal.ofReal (2 / s ^ 2) ∂volume = ENNReal.ofReal (2 / a) := by
  have hr (s : ℝ) (hs : s ∈ Ioi a) :
      2 / s ^ (2 : ℕ) = 2 * s ^ (-2 : ℝ) := by
    have hs' : 0 < s := ha.trans hs
    rw [show (-2 : ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg hs'.le,Real.rpow_two,div_eq_mul_inv]
  have hi : IntegrableOn (fun s : ℝ => 2 * s ^ (-2 : ℝ)) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha).const_mul 2
  have he : (fun s : ℝ => 2 / s ^ (2:ℕ)) =ᵐ[volume.restrict (Ioi a)] fun s => 2 * s ^ (-2:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hr s hs
  have hn : ∀ᵐ s ∂volume.restrict (Ioi a), 0 ≤ 2 * s ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (ha.trans hs).le _)
  have he' : (fun s : ℝ => ENNReal.ofReal (2 / s ^ (2:ℕ))) =ᵐ[volume.restrict (Ioi a)]
      (fun s => ENNReal.ofReal (2 * s ^ (-2:ℝ))) :=
    he.mono (fun _ hs => congrArg ENNReal.ofReal hs)
  rw [lintegral_congr_ae he',← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha]
  congr 1
  norm_num [show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg ha.le,div_eq_mul_inv]
