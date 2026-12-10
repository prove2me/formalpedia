-- Prove2me | solution 1 for zetaF_right_bound_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T00:59:51.236676+00:00
-- url     : https://prove2.me/submissions/d88100a0-6b2d-4bfc-860c-f72db3b309b6

import Mathlib
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book

open Complex Metric ArithmeticFunction
open scoped Real Topology
open Helfgott

abbrev C1 := zetaFacts_rect_gtail_book

noncomputable def C3l : ℝ := ∑' n : ℕ, (Λ n) * (n : ℝ) ^ (-(3 / 2 : ℝ))

theorem summable_C3l : Summable fun n : ℕ => (Λ n) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((3 / 2 : ℝ) : ℂ)) (by norm_num)
  refine hΛ.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    simp

theorem right_bound_zeta_l (y : ℝ) :
    ‖logDeriv riemannZeta (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C3l := by
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) + y * I with hs
  have hs1 : 1 < s.re := by simp [hs]; norm_num
  have hsre : s.re = 3 / 2 := by simp [hs]
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ 1) hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs1,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (1 : DirichletCharacter ℂ 1) hs1] at hL
  rw [DirichletCharacter.LFunction_modOne_eq] at hL
  have e : logDeriv riemannZeta s =
      -LSeries ((fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) * fun n : ℕ => (Λ n : ℂ)) s := by
    rw [hL, logDeriv_apply]; ring
  rw [e, norm_neg]
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1) hs1
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine hsum.norm.tsum_le_tsum (fun n => ?_) summable_C3l
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · have hχ1 : ‖((1 : DirichletCharacter ℂ 1)) n‖ ≤ 1 :=
      DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) n
    rw [hsre, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]
    have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    gcongr
    exact mul_le_of_le_one_left hΛ hχ1

theorem logDeriv_zetaF_eq_l {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaF s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hev : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using C1.1.2.2.2.2.2 t ht
  have hd : deriv zetaF s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id s).sub_const 1).mul
      (differentiableAt_riemannZeta hs).hasDerivAt).deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [logDeriv_apply, logDeriv_apply, hd]
  simp only [C1.1.2.2.2.2.2 s hs]
  field_simp

theorem norm_logDeriv_zetaF_right_l (y : ℝ) :
    ‖logDeriv zetaF (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C3l + 2 := by
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = 3 / 2 := by simp [hs]
  have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
  rw [logDeriv_zetaF_eq_l hs1 (riemannZeta_ne_zero_of_one_lt_re (by rw [hsre]; norm_num))]
  have h1 : ‖1 / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hsre] at this
    norm_num at this ⊢; linarith
  have h2 := right_bound_zeta_l y
  refine (norm_add_le _ _).trans ?_
  linarith

theorem solution :
    ∀ y : ℝ, ‖logDeriv riemannZeta (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n) * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      ‖logDeriv zetaF (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n) * (n : ℝ) ^ (-(3 / 2 : ℝ))) + 2 := by
  intro y
  constructor
  · simpa [C3l] using right_bound_zeta_l y
  · simpa [C3l] using norm_logDeriv_zetaF_right_l y
