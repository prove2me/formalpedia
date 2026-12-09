-- Prove2me | solution 1 for Suzuki2026.nm2_angle_n5
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:13:15.583087+00:00
-- url     : https://prove2.me/submissions/c2b556ae-2538-407f-965b-38c2d9025a55

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib
open Suzuki2026

open Matrix

theorem solution (a : ℝ) (ha : Real.pi / 3 < a) (ha' : a < Real.arccos (2 / 5)) :
    AngleCond (theta5 a) := by
  have hapi : a ≤ Real.pi := le_trans ha'.le (Real.arccos_le_pi _)
  have hc : Real.cos a < 1 / 2 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hapi ha
    rwa [Real.cos_pi_div_three] at this
  have hcb : Real.cos (Real.arccos (Real.cos a + 1 / 2)) = Real.cos a + 1 / 2 := by
    apply Real.cos_arccos
    · linarith [Real.neg_one_le_cos a]
    · linarith
  unfold AngleCond theta5
  simp only [Fin.sum_univ_five]
  have hcb2 : Real.cos (Real.arccos (Real.cos a + 2⁻¹)) = Real.cos a + 2⁻¹ := by
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num]; exact hcb
  have r1 : (2 : ℝ) * (a / 2) = a := by ring
  have r2 : (2 : ℝ) * (-a / 2) = -a := by ring
  have r3 : ∀ x : ℝ, (2 : ℝ) * ((Real.pi + x) / 2) = Real.pi + x := fun x => by ring
  have r4 : ∀ x : ℝ, (2 : ℝ) * ((Real.pi - x) / 2) = Real.pi - x := fun x => by ring
  apply Complex.ext
  · simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
    rw [r1, r2, r3, r4, Real.cos_neg, Real.cos_add, Real.cos_sub, Real.cos_pi, Real.sin_pi, hcb2]
    ring
  · simp [Complex.exp_im, Complex.mul_re, Complex.mul_im]
    rw [r1, r2, r3, r4, Real.sin_neg, Real.sin_add, Real.sin_sub, Real.cos_pi, Real.sin_pi]
    ring


