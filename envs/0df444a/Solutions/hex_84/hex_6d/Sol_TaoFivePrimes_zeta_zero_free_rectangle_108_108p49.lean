-- Prove2me | solution 1 for TaoFivePrimes.zeta_zero_free_rectangle_108_108p49
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-27T18:16:23.876499+00:00
-- url     : https://prove2.me/submissions/1aadaeaa-6961-4f5b-a48b-43c3d0713dfd

import Mathlib.Tactic
import Theorems.hex_37.hex_c9.Thm_TaoFivePrimes_rh106p5_xi_approximation_extended
import Theorems.hex_51.hex_4e.Thm_TaoFivePrimes_rh108to108p49_polynomial_negative

set_option autoImplicit false
open Complex

private lemma rectangle_norm (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (ha : 108 ≤ s.im) (hb : s.im ≤ (10849/100:ℝ)) :
    ‖s-RH1000Analytic.CertifiedLocalXi.center (213/2)‖ ≤ (103/50:ℝ) := by
  have hx : |s.re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hy : |s.im-213/2| ≤ 199/100 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hx2 : (s.re-1/2)^2 ≤ (1/2:ℝ)^2 := by nlinarith [abs_nonneg (s.re-1/2),sq_abs (s.re-1/2)]
  have hy2 : (s.im-213/2)^2 ≤ (199/100:ℝ)^2 := by nlinarith [abs_nonneg (s.im-213/2),sq_abs (s.im-213/2)]
  have hn : ‖s-RH1000Analytic.CertifiedLocalXi.center (213/2)‖^2 =
      (s.re-1/2)^2+(s.im-213/2)^2 := by
    rw [←Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply,RH1000Analytic.CertifiedLocalXi.center,pow_two]
  nlinarith [norm_nonneg (s-RH1000Analytic.CertifiedLocalXi.center (213/2))]

private lemma xi_nonzero_implies_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hXi : RH1000Analytic.CertifiedLocalXi.xi s ≠ 0) : riemannZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at h0
  have hs1 : s ≠ 1 := fun h => by simp [h] at h1
  have h1s : (1:ℂ)-s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [riemannZeta_def_of_ne_zero hs0]
  intro hz
  rcases div_eq_zero_iff.mp hz with hz | hz
  · apply hXi
    have hh := completedRiemannZeta_eq s
    rw [hz] at hh
    have hsum : completedRiemannZeta₀ s=1/s+1/(1-s) := by linear_combination -hh
    unfold RH1000Analytic.CertifiedLocalXi.xi
    rw [hsum]
    field_simp
    ring
  · exact Complex.Gammaℝ_ne_zero_of_re_pos h0 hz

theorem solution (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (ha : 108 ≤ s.im) (hb : s.im ≤ (10849/100:ℝ)) : riemannZeta s ≠ 0 := by
  apply xi_nonzero_implies_zeta h0 h1
  have he := TaoFivePrimes.rh106p5_xi_approximation_extended s
    (rectangle_norm s h0.le h1.le ha hb)
  have hp := TaoFivePrimes.rh108to108p49_polynomial_negative s h0.le h1.le ha hb
  intro hz
  rw [hz,mul_zero,zero_sub,norm_neg] at he
  have hreal := Complex.abs_re_le_norm
    (TaoFivePrimes_RHLocalRoundedPolynomial TaoFivePrimes_RH106To107RoundedCoefficients 40 (213/2) s)
  have hle : -(TaoFivePrimes_RHLocalRoundedPolynomial TaoFivePrimes_RH106To107RoundedCoefficients
    40 (213/2) s).re ≤ |(TaoFivePrimes_RHLocalRoundedPolynomial
      TaoFivePrimes_RH106To107RoundedCoefficients 40 (213/2) s).re| := neg_le_abs _
  linarith
