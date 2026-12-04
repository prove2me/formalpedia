-- Prove2me | solution 1 for LefebvreVariations.li_first_coefficient_pos
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T07:29:46.926246+00:00
-- url     : https://prove2.me/submissions/24ecb208-e5a3-4732-bbd0-3748e1d2e26e

import Mathlib

set_option autoImplicit false

/-- `log (4π) - 2 < γ`, via `γ > H₁₅ - log 16` and `64π < exp (H₁₅ + 2)`. -/
private lemma log_four_pi_sub_two_lt_gamma :
    Real.log (4 * Real.pi) - 2 < Real.eulerMascheroniConstant := by
  refine lt_trans ?_ (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 15)
  have hH : Real.eulerMascheroniSeq 15 = 1195757 / 360360 - Real.log 16 := by
    rw [Real.eulerMascheroniSeq]
    norm_num [harmonic, Finset.sum_range_succ]
  rw [hH]
  have hm := Real.log_mul (x := 4 * Real.pi) (y := 16) (by positivity) (by norm_num)
  have h1 : Real.log (4 * Real.pi * 16) < 1195757 / 360360 + 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 16)
    have hp := Real.pi_lt_d2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ]
    norm_num
    linarith
  linarith

private lemma re_Lambda0_one_pos : 0 < (completedRiemannZeta₀ 1).re := by
  rw [completedRiemannZeta₀_one]
  have hl : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    rfl
  rw [hl]
  have := log_four_pi_sub_two_lt_gamma
  simp only [Complex.add_re, Complex.div_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  norm_num
  nlinarith

theorem solution :
    let xi (s : ℂ) : ℂ := (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2
    0 < ((iteratedDeriv (0 + 1) (fun s : ℂ => s ^ (0 : ℕ) * Complex.log (xi s)) 1) /
      ((0 : ℕ).factorial : ℂ)).re := by
  intro xi
  have hxi : HasDerivAt xi (completedRiemannZeta₀ 1 / 2) 1 := by
    have hL := (differentiable_completedZeta₀ 1).hasDerivAt
    have hp : HasDerivAt (fun s : ℂ => s * (s - 1)) (1 * (1 - 1) + 1 * 1) 1 :=
      (hasDerivAt_id 1).mul ((hasDerivAt_id 1).sub_const 1)
    have h := ((hp.mul hL).const_add 1).div_const 2
    exact h.congr_deriv (by ring)
  have hxi1 : xi 1 = 1 / 2 := by simp [xi]
  have hslit : xi 1 ∈ Complex.slitPlane := by
    rw [hxi1, Complex.mem_slitPlane_iff]; left; norm_num
  have hlog := hxi.clog hslit
  have hf : (fun s : ℂ => s ^ (0 : ℕ) * Complex.log (xi s)) = fun s => Complex.log (xi s) := by
    funext s; simp
  rw [hf, zero_add, iteratedDeriv_one, hlog.deriv, hxi1]
  have h2 : completedRiemannZeta₀ 1 / 2 / (1 / 2) / ((0 : ℕ).factorial : ℂ) =
      completedRiemannZeta₀ 1 := by
    simp
  rw [h2]
  exact re_Lambda0_one_pos
