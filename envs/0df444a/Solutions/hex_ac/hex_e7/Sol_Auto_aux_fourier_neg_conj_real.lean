-- Prove2me | solution 1 for Auto.aux_fourier_neg_conj_real
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:58:05.647461+00:00
-- url     : https://prove2.me/submissions/076c7fb2-1552-4626-9625-e07590f8353b

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(phi : ℝ → ℝ) (w : ℝ) :
    FourierTransform.fourier (fun u => (phi u : ℂ)) (-w) =
      (starRingEnd ℂ) (FourierTransform.fourier (fun u => (phi u : ℂ)) w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  congr 1; funext v
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast; ring
