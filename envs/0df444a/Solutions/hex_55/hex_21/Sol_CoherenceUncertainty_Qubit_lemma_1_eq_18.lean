-- Prove2me | solution 1 for CoherenceUncertainty.Qubit.lemma_1_eq_18
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:50:38.383979+00:00
-- url     : https://prove2.me/submissions/cbe3199c-12d9-4b0e-9b05-08f77ffef7c4

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped InnerProductSpace ComplexConjugate Matrix

set_option autoImplicit false

theorem solution (x z r : EuclideanSpace ℂ (Fin 2))
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hr : ‖r‖ = 1) :
    1 - Real.sqrt (‖inner ℂ x z‖ ^ 2) ≤ ‖inner ℂ r x‖ ^ 2 + ‖inner ℂ r z‖ ^ 2 := by
  let a : ℂ := inner ℂ r x
  let b : ℂ := inner ℂ r z
  let c : ℂ := inner ℂ x z
  have hxr : inner ℂ x r = conj a := (inner_conj_symm x r).symm
  have hzr : inner ℂ z r = conj b := (inner_conj_symm z r).symm
  have hzx : inner ℂ z x = conj c := (inner_conj_symm z x).symm
  have hrr : inner ℂ r r = 1 := by simp [hr]
  have hxx : inner ℂ x x = 1 := by simp [hx]
  have hzz : inner ℂ z z = 1 := by simp [hz]
  have hdet : (Matrix.gram ℂ ![r, x, z]).det = 0 := by
    by_contra h
    have hdim := (Matrix.linearIndependent_of_det_gram_ne_zero h).fintype_card_le_finrank
    norm_num at hdim
  rw [Matrix.det_fin_three] at hdet
  change inner ℂ r r * inner ℂ x x * inner ℂ z z
      - inner ℂ r r * c * inner ℂ z x
      - a * inner ℂ x r * inner ℂ z z
      + a * c * inner ℂ z r
      + b * inner ℂ x r * inner ℂ z x
      - b * inner ℂ x x * inner ℂ z r = 0 at hdet
  rw [hrr, hxx, hzz, hxr, hzr, hzx] at hdet
  have hgram : 1 - ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2
      + 2 * (a * c * conj b).re = 0 := by
    have h := congrArg Complex.re hdet
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.zero_re] at h
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    nlinarith only [h]
  have hreal : -(‖a‖ * ‖c‖ * ‖b‖) ≤ (a * c * conj b).re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (a * c * conj b))).1
    simpa only [norm_mul, Complex.norm_conj] using h
  have hab : 2 * ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hscaled := mul_le_mul_of_nonneg_left hab (norm_nonneg c)
  have hmul : (1 + ‖c‖) * (1 - ‖c‖)
      ≤ (1 + ‖c‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith only [hgram, hreal, hscaled]
  have hcpos : 0 < 1 + ‖c‖ := by positivity
  have hmain := le_of_mul_le_mul_left hmul hcpos
  rw [Real.sqrt_sq (norm_nonneg _)]
  exact hmain
