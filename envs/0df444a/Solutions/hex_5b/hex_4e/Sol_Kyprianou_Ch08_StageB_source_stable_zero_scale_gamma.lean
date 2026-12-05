-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_stable_zero_scale_gamma
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:15:36.201299+00:00
-- url     : https://prove2.me/submissions/834718b0-d785-45f8-916f-b933e600928f

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set
open Kyprianou.Ch08
set_option autoImplicit false

theorem solution (α : ℝ) (ha : 1 < α) (W : ℝ → ℝ)
    (hw : IsQScale (fun v : ℝ => v ^ α) 0 W) :
    ∀ x : ℝ, 0 < x → W x = x ^ (α - 1) / Real.Gamma α := by
  have ha0 : 0 < α := lt_trans zero_lt_one ha
  have hGamma : 0 < Real.Gamma α := Real.Gamma_pos_of_pos ha0
  have hRoot := hw.1.2.1
  change 0 ≤ Phi (fun v : ℝ => v ^ α) 0 ∧
    (Phi (fun v : ℝ => v ^ α) 0) ^ α = 0 at hRoot
  have hPhi : Phi (fun v : ℝ => v ^ α) 0 = 0 := by
    by_contra h
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hRoot.1 (Ne.symm h)) α).ne' hRoot.2
  refine AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq W
    (fun x : ℝ => x ^ (α - 1) / Real.Gamma α) 0
    (hw.2.2.2.1.mono Ioi_subset_Ici_self) ?_
    (fun x hx => hw.2.2.1 x) ?_ ?_
  · intro x hx
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hx))).div
      continuousAt_const hGamma.ne').continuousWithinAt
  · intro x hx
    exact div_nonneg (Real.rpow_nonneg hx.le _) hGamma.le
  · intro β hβ
    have hBelow : Phi (fun v : ℝ => v ^ α) 0 < β := by rwa [hPhi]
    have hWβ := hw.2.2.2.2.2 β hβ.le hBelow
    have hC : (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) *
        (x ^ (α - 1) / Real.Gamma α)) = (β ^ α)⁻¹ := by
      calc
        _ = (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-(β * x))) /
            Real.Gamma α := by
              rw [← integral_div]
              apply setIntegral_congr_fun measurableSet_Ioi
              intro x hx
              change Real.exp (-β * x) * (x ^ (α - 1) / Real.Gamma α) =
                (x ^ (α - 1) * Real.exp (-(β * x))) / Real.Gamma α
              rw [neg_mul, ← mul_div_assoc, mul_comm (Real.exp (-(β * x)))]
        _ = ((1 / β) ^ α * Real.Gamma α) / Real.Gamma α := by
          rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha0 hβ]
        _ = _ := by
          rw [mul_div_cancel_right₀ _ hGamma.ne', Real.div_rpow zero_le_one hβ.le, Real.one_rpow, one_div]
    refine ⟨hWβ.1, Integrable.of_integral_ne_zero ?_, ?_⟩
    · rw [hC]
      exact inv_ne_zero (Real.rpow_pos_of_pos hβ _).ne'
    · rw [hWβ.2, hC, sub_zero]
