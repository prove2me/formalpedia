-- Prove2me | solution 1 for Noba2021.Bridges.characteristicRealExponentBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:51:13.16841+00:00
-- url     : https://prove2.me/submissions/a26b0d14-ab12-4043-a95e-833745c84a2e

import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Mathlib
set_option autoImplicit false

theorem solution (z : ℂ) (C : ℝ) (h0 : z.re ≤ 0) (hC : -C ≤ z.re) :
    0 ≤ 1 - (Complex.exp z).re ∧
    -z.re ≤ Real.exp C * (1 - (Complex.exp z).re) ∧
    1 - (Complex.exp z).re ≤ -z.re + z.im^2/2 := by
  rw [Complex.exp_re]
  have hp := Real.exp_pos z.re
  have he : Real.exp z.re ≤ 1 := Real.exp_le_one_iff.mpr h0
  have hcos := Noba2021.Bridges.cosineSecondOrderBound z.im
  have hsplit : 1 - Real.exp z.re * Real.cos z.im =
      1 - Real.exp z.re + Real.exp z.re * (1 - Real.cos z.im) := by ring
  have hbase : 0 ≤ 1 - Real.exp z.re := sub_nonneg.mpr he
  have hnum : 1 - Real.exp z.re ≤ -z.re := by linarith [Real.add_one_le_exp z.re]
  have hterm : Real.exp z.re * (1 - Real.cos z.im) ≤ z.im^2/2 :=
    (mul_le_mul_of_nonneg_right he hcos.1).trans (by simpa using hcos.2.1)
  have heC : Real.exp (-C) ≤ Real.exp z.re := Real.exp_le_exp.mpr hC
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z.re)) hp.le
  have hcancel : Real.exp (-z.re) * Real.exp z.re = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hcancelC : Real.exp C * Real.exp (-C) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h1 : -z.re * Real.exp (-C) ≤ 1 - Real.exp z.re := by
    have hh := mul_le_mul_of_nonneg_left heC (neg_nonneg.mpr h0)
    rw [hcancel] at hmul
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos C).le
  have h3 : -z.re ≤ Real.exp C * (1 - Real.exp z.re) := by
    calc
      _ = Real.exp C * (-z.re * Real.exp (-C)) := by linear_combination z.re * hcancelC
      _ ≤ _ := h2
  rw [hsplit]
  have hn := mul_nonneg hp.le hcos.1
  refine ⟨add_nonneg hbase hn, h3.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn)
    (Real.exp_pos C).le), by linarith⟩
