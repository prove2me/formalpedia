-- Prove2me | solution 1 for Noba2021.Bridges.boundedAntitonePrimitiveGlobalShape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:24:30.041726+00:00
-- url     : https://prove2.me/submissions/dd5663d6-9011-4fca-9c39-3027c946926d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
set_option autoImplicit false

theorem solution (f d : ℝ → ℝ) (β : ℝ)
    (hd : Antitone d) (hb : ∀ x, 1 ≤ d x ∧ d x ≤ β)
    (hf : ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) :
    Slopes f β ∧ ConcaveOn ℝ univ f := by
  have hI (x y : ℝ) : IntervalIntegrable d volume x y :=
    (hd.antitoneOn _).intervalIntegrable
  have hLoHi (x y : ℝ) (hxy : x ≤ y) :
      (y-x)*d y ≤ f y-f x ∧ f y-f x ≤ (y-x)*d x := by
    rw [hf x y hxy]
    constructor
    · have h := intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hI x y)
        (fun u hu => hd hu.2)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
    · have h := intervalIntegral.integral_mono_on hxy (hI x y) intervalIntegrable_const
        (fun u hu => hd hu.1)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  constructor
  · intro x y hxy
    have H := hLoHi x y hxy
    have hh : y-x ≤ (y-x)*d y := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb y).1 (sub_nonneg.mpr hxy)
    exact ⟨hh.trans H.1,
      H.2.trans ((mul_le_mul_of_nonneg_left (hb x).2 (sub_nonneg.mpr hxy)).trans_eq (mul_comm _ _))⟩
  · refine concaveOn_of_slope_anti_adjacent (convex_univ) (fun {x y z} _ _ hxy hyz => ?_)
    have H₁ := (hLoHi x y hxy.le).1
    have H₂ := (hLoHi y z hyz.le).2
    exact ((div_le_iff₀ (sub_pos.mpr hyz)).mpr (by simpa only [mul_comm] using H₂)).trans
      ((le_div_iff₀ (sub_pos.mpr hxy)).mpr (by simpa only [mul_comm] using H₁))
