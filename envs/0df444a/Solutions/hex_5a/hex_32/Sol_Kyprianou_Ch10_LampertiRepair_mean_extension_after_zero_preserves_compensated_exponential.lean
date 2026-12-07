-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.mean_extension_after_zero_preserves_compensated_exponential
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:45:48.52859+00:00
-- url     : https://prove2.me/submissions/c956cd9d-aced-4928-8f52-ff9f16c682be

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
set_option autoImplicit false

theorem solution (H : ℝ → ℝ) (ψ a L : ℝ)
    (hH : ∀ s t, IntervalIntegrable H volume s t) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hfreeze : ∀ t ≥ L, H t = 1) :
    let G := fun t : ℝ => if t ≤ L then H t else Real.exp (ψ * (t - L))
    G a - ψ * (∫ s in (0:ℝ)..a, G s) =
      H a - ψ * (∫ s in (0:ℝ)..min a L, H s) := by
  dsimp only
  let G := fun t : ℝ => if t ≤ L then H t else Real.exp (ψ * (t - L))
  change G a - ψ * (∫ s in (0:ℝ)..a, G s) =
      H a - ψ * (∫ s in (0:ℝ)..min a L, H s)
  by_cases h : a ≤ L
  · have eqI : (∫ s in (0:ℝ)..a, G s) = ∫ s in (0:ℝ)..a, H s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ha] at hs
      exact if_pos (hs.2.trans h)
    simp only [G, if_pos h, min_eq_left h] at *
    rw [eqI]
  · have hLa : L ≤ a := le_of_lt (lt_of_not_ge h)
    have hEl : Continuous (fun t : ℝ => Real.exp (ψ * (t - L))) := by fun_prop
    have e₁ : EqOn G H (uIcc 0 L) := by
      intro s hs
      rw [uIcc_of_le hL] at hs
      exact if_pos hs.2
    have e₂ : EqOn G (fun t : ℝ => Real.exp (ψ * (t - L))) (uIcc L a) := by
      intro s hs
      rw [uIcc_of_le hLa] at hs
      rcases lt_or_eq_of_le hs.1 with hls | hls
      · exact if_neg hls.not_ge
      · subst s
        simp [G, hfreeze L le_rfl]
    have hI₁ : IntervalIntegrable G volume 0 L :=
      (hH 0 L).congr (e₁.symm.mono Ioc_subset_Icc_self)
    have hI₂ : IntervalIntegrable G volume L a :=
      (hEl.intervalIntegrable L a).congr (e₂.symm.mono Ioc_subset_Icc_self)
    have hInt : (∫ s in L..a, ψ * Real.exp (ψ * (s-L))) = Real.exp (ψ * (a-L)) - 1 := by
      have hD (s : ℝ) :
          HasDerivAt (fun t : ℝ => Real.exp (ψ * (t - L)))
            (ψ * Real.exp (ψ * (s - L))) s := by
        simpa only [id_eq,mul_one,mul_comm] using
          (((hasDerivAt_id s).sub_const L).const_mul ψ).exp
      simpa only [sub_self,mul_zero,Real.exp_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hD s) ((continuous_const.mul hEl).intervalIntegrable L a)
    rw [intervalIntegral.integral_const_mul] at hInt
    rw [← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂,
      intervalIntegral.integral_congr e₁, intervalIntegral.integral_congr e₂,
      min_eq_right hLa, hfreeze a hLa]
    change (if a ≤ L then H a else Real.exp (ψ * (a - L))) - _ = _
    rw [if_neg h]
    linarith
