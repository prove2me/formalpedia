-- Prove2me | solution 1 for CVQKD.Gaussian.betaIntegral_eq_inv
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:08.572956+00:00
-- url     : https://prove2.me/submissions/69c97dce-0642-431a-bd8c-c8e3a5327e38

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial

noncomputable section

section
open MeasureTheory Set Polynomial
open scoped BigOperators
namespace CVQKD.Gaussian

private theorem cumulative_derivative (N j : ℕ) :
    (cumulativePolynomial N j).derivative =
      -(N : ℝ[X]) * bernsteinPolynomial ℝ (N - 1) j := by
  induction j with
  | zero => simp [cumulativePolynomial, bernsteinPolynomial.derivative_zero]
  | succ j ih =>
    have h : cumulativePolynomial N (j + 1) =
        cumulativePolynomial N j + bernsteinPolynomial ℝ N (j + 1) := by
      simp only [cumulativePolynomial, Finset.sum_range_succ]
    rw [h, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

private theorem cumulative_eval_zero (N j : ℕ) :
    (cumulativePolynomial N j).eval 0 = 1 := by
  simp [cumulativePolynomial, Polynomial.eval_finsetSum, bernsteinPolynomial.eval_at_0]

private theorem cumulative_eval_one (N j : ℕ) (hj : j < N) :
    (cumulativePolynomial N j).eval 1 = 0 := by
  simp only [cumulativePolynomial, eval_finsetSum]
  apply Finset.sum_eq_zero
  intro r hr
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp [bernsteinPolynomial.eval_at_1, ne_of_lt (hrj.trans_lt hj)]

private theorem cumulative_hasDerivAt {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (cumulativePolynomial (n + j - 3) j).eval t)
      (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ) * betaDensity n j t) t := by
  have h1 : n + j - 3 - 1 = n + j - 4 := by omega
  have h2 : n + j - 4 - j = n - 4 := by omega
  have hp := (cumulativePolynomial (n + j - 3) j).hasDerivAt t
  simp only [cumulative_derivative, eval_mul, eval_neg, eval_natCast, bernsteinPolynomial,
    eval_pow, eval_X, eval_sub, eval_one, h1, h2] at hp
  convert! hp using 1
  simp only [betaDensity]
  ring

private theorem coefficient_pos {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    0 < ((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ) := by
  apply mul_pos
  · exact_mod_cast (show 0 < n + j - 3 by omega)
  · exact_mod_cast Nat.choose_pos (show j ≤ n + j - 4 by omega)

private theorem coefficient_mul_tail {n : ℕ} (hn : 4 ≤ n) (j : ℕ) (η : ℝ) :
    (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)) * betaTail n j η =
      (cumulativePolynomial (n + j - 3) j).eval η := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := η) (b := 1) (fun t _ => cumulative_hasDerivAt hn j t)
    ((intervalIntegrable_betaDensity n j η 1).const_mul
      (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)))
  rw [cumulative_eval_one _ _ (by omega), zero_sub,
    intervalIntegral.integral_const_mul] at hftc
  change (-((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)) * betaTail n j η = _ at hftc
  nlinarith
end CVQKD.Gaussian
end

open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem solution {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    betaIntegral n j =
      (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ))⁻¹ := by
  have h := coefficient_mul_tail hn j 0
  rw [cumulative_eval_zero] at h
  change (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ)) * betaIntegral n j = 1 at h
  rw [← one_div]
  exact (eq_div_iff (ne_of_gt (coefficient_pos hn j))).2 (by nlinarith [h])
