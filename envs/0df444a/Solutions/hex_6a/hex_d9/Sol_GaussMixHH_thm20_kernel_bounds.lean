-- Prove2me | solution 1 for GaussMixHH.thm20_kernel_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:54.605777+00:00
-- url     : https://prove2.me/submissions/dff17051-1ce4-4e8b-84a0-d3cac3d7c374

import Mathlib
import Definitions.hex_b1.hex_8b.Def_GaussMixHH_GridFit

open Complex GaussMixHH

theorem solution (n : ℕ) (θ u : ℝ) (hθ : 0 ≤ θ) (hθ2 : θ ≤ 1 / 2) (hu : 0 ≤ u) :
    ‖kernelK n u θ‖ ≤ Real.exp (-(θ ^ 2 * u)) ∧
    ‖deriv (fun v : ℝ => kernelK n v θ) u‖ ≤ θ ∧
    (wfun θ).re = -(2 * θ ^ 2) / (1 + 4 * θ ^ 2) ∧
    -(2 * θ ^ 2) / (1 + 4 * θ ^ 2) ≤ -θ ^ 2 ∧
    ‖wfun θ‖ ≤ θ ∧
    ‖gaussFactor n θ‖ ≤ 1 := by
  have hsq : normSq (1 - 2 * I * θ) = 1 + 4 * θ ^ 2 := by
    norm_num [normSq_apply, mul_re, mul_im]
    ring
  have hden : 1 ≤ ‖(1 - 2 * I * θ : ℂ)‖ := by
    simpa [mul_re, mul_im] using Complex.re_le_norm (1 - 2 * I * θ)
  have hre : (wfun θ).re = -(2 * θ ^ 2) / (1 + 4 * θ ^ 2) := by
    rw [wfun, div_re, hsq]
    norm_num [mul_re, mul_im]
    ring
  have hle : -(2 * θ ^ 2) / (1 + 4 * θ ^ 2) ≤ -θ ^ 2 := by
    have hupper : 1 + 4 * θ ^ 2 ≤ 2 := by
      nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθ2)]
    rw [div_le_iff₀ (by positivity : 0 < 1 + 4 * θ ^ 2)]
    linarith only [mul_le_mul_of_nonneg_left hupper (sq_nonneg θ)]
  have hw : ‖wfun θ‖ ≤ θ := by
    rw [wfun, norm_div, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hθ]
    exact div_le_self hθ hden
  have hg : ‖gaussFactor n θ‖ ≤ 1 := by
    rw [gaussFactor, show -(n : ℂ) / 2 = ((-(n : ℝ) / 2 : ℝ) : ℂ) by simp [ofReal_div],
      norm_cpow_real]
    exact Real.rpow_le_one_of_one_le_of_nonpos hden
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
  have hk : ‖kernelK n u θ‖ ≤ Real.exp (-(θ ^ 2 * u)) := by
    rw [kernelK, norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    apply (mul_le_of_le_one_left (Real.exp_pos _).le hg).trans
    rw [Real.exp_le_exp, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (hre.le.trans hle) hu
  refine ⟨hk, ?_, hre, hle, hw, hg⟩
  have hd : HasDerivAt (fun v : ℝ => kernelK n v θ) (kernelK n u θ * wfun θ) u := by
    simpa only [kernelK, mul_one, mul_assoc] using
      (((hasDerivAt_id' (u : ℂ)).const_mul (wfun θ)).cexp.const_mul (gaussFactor n θ)).comp_ofReal
  have hk1 : ‖kernelK n u θ‖ ≤ 1 :=
    hk.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg θ) hu)))
  rw [hd.deriv, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hk1).trans hw
