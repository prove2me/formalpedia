-- Prove2me | solution 1 for ScutaruFid.thermal_kernel
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:44:31.830879+00:00
-- url     : https://prove2.me/submissions/efe309d4-4f0e-4c33-b784-b8e9efc6710b

import Mathlib
import Definitions.hex_a9.hex_b8.Def_ScutaruFid_stateKernel

open ScutaruFid

theorem solution (β : ℝ) (hβ : 0 < β) (x y : ℝ) :
    stateKernel (!![Real.cosh (β / 2) / Real.sinh (β / 2), 0; 0, Real.cosh (β / 2) / Real.sinh (β / 2)])
        0 x y =
      Complex.exp ((-(1 / 2) * (Real.cosh β / Real.sinh β) * (x ^ 2 + y ^ 2) + x * y / Real.sinh β -
        Real.log (Real.sqrt (Real.pi / Real.tanh (β / 2))) : ℝ) : ℂ) := by
  have hs : 0 < Real.sinh (β / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc : 0 < Real.cosh (β / 2) := Real.cosh_pos _
  have hcb : Real.cosh β = Real.cosh (β / 2) ^ 2 + Real.sinh (β / 2) ^ 2 := by
    rw [← Real.cosh_two_mul]; ring_nf
  have hsb : Real.sinh β = 2 * Real.sinh (β / 2) * Real.cosh (β / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have htb : Real.tanh (β / 2) = Real.sinh (β / 2) / Real.cosh (β / 2) := Real.tanh_eq_sinh_div_cosh _
  set c := Real.cosh (β / 2)
  set s := Real.sinh (β / 2)
  have hP : 0 < Real.pi * (c / s) := by positivity
  have hpt : Real.pi / Real.tanh (β / 2) = Real.pi * (c / s) := by rw [htb]; field_simp
  rw [hpt, hcb, hsb]
  unfold stateKernel
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Pi.zero_apply]
  set a : ℝ := ((c / s * (c / s) - 0 * 0) + 1) / (4 * (c / s))
  set b : ℝ := -((c / s * (c / s) - 0 * 0) - 1) / (4 * (c / s))
  have ha : (((c / s * (c / s) - 0 * 0 + 1) / (4 * (c / s)) : ℝ) : ℂ) - Complex.I * ((0 / (2 * (c / s)) : ℝ) : ℂ)
      = (a : ℂ) := by simp [a]
  rw [ha, Complex.star_def, Complex.conj_ofReal]
  have hsq : (((Real.sqrt (Real.pi * (c / s)))⁻¹ : ℝ) : ℂ)
      = Complex.exp ((-(Real.log (Real.pi * (c / s)) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hP]
    congr 3; ring
  rw [Real.log_sqrt hP.le, hsq, ← Complex.exp_add]
  have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have ha' : a = (c ^ 2 + s ^ 2) / (4 * s * c) := by
    simp only [a]; field_simp; ring
  have hb' : b = -1 / (4 * s * c) := by
    simp only [b]; field_simp; linear_combination (-1 : ℝ) * hcs
  congr 1
  rw [ha', hb']
  push_cast
  field_simp
  ring
