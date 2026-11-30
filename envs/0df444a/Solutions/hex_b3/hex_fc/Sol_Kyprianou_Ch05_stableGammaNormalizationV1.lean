-- Prove2me | solution 1 for Kyprianou.Ch05.stableGammaNormalizationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:49:55.782406+00:00
-- url     : https://prove2.me/submissions/9ad04467-f2c0-4f4b-bb62-79cc82ff1e4e

import Mathlib
import Theorems.hex_a9.hex_db.Thm_Kyprianou_Ch01_stableGammaNegativeRecurrence
set_option autoImplicit false
theorem solution (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) : 1 / (Real.Gamma alpha * (-Real.Gamma (-alpha))) = alpha * Real.sin (Real.pi * alpha) / Real.pi := by
  have h := Real.Gamma_mul_Gamma_one_sub alpha
  have hrec := Kyprianou.Ch01.stableGammaNegativeRecurrence alpha ha hb
  have hg : 0 < Real.Gamma alpha := Real.Gamma_pos_of_pos ha
  have hg1 : 0 < Real.Gamma (1-alpha) := Real.Gamma_pos_of_pos (sub_pos.mpr hb)
  have hs : 0 < Real.sin (Real.pi * alpha) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hmul := (eq_div_iff (ne_of_gt hs)).mp h
  rw [hrec]
  field_simp [ne_of_gt ha, ne_of_gt hg, ne_of_gt hg1, ne_of_gt hs, Real.pi_ne_zero]
  simp only [mul_comm alpha Real.pi]
  linear_combination -hmul
