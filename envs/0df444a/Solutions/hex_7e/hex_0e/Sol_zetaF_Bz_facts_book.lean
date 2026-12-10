-- Prove2me | solution 1 for zetaF_Bz_facts_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T01:19:43.839073+00:00
-- url     : https://prove2.me/submissions/974b7f4f-96a9-4302-9f5b-000d3232702e

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book

open Complex Metric Set Filter
open scoped Real Topology
open Helfgott

abbrev C1 := zetaFacts_rect_gtail_book


theorem Bz_ge_l (T : ℝ) : 4e5 * (|T| + 22) ^ 3 ≤ Bz T := by
  unfold Bz
  have : 1 ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
  have h0 : 0 ≤ 4e5 * (|T| + 22) ^ 3 := by positivity
  nlinarith

theorem one_le_Bz_l (T : ℝ) : 1 ≤ Bz T := by
  have := Bz_ge_l T
  have h : (1:ℝ) ≤ 4e5 * (|T| + 22) ^ 3 := by
    have : (22:ℝ) ^ 3 ≤ (|T| + 22) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg T]) 3
    nlinarith
  linarith

theorem Bz_mono_l {T T' : ℝ} (h : |T| ≤ |T'|) : Bz T ≤ Bz T' := by
  unfold Bz
  have h1 : (|T| + 22) ^ 3 ≤ (|T'| + 22) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : Real.exp (π * (|T| + 10) / 2) ≤ Real.exp (π * (|T'| + 10) / 2) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)

theorem hc2 : (∑' n : ℕ, (1:ℂ) / (n:ℂ) ^ (2:ℂ)) = ((π:ℂ) ^ 2 / 6) := by
  rw [← zeta_eq_tsum_one_div_nat_cpow (s := 2) (by norm_num)]
  exact riemannZeta_two

theorem norm_inv_cpow_two {n : ℕ} {s : ℂ} (hs : s.re = 2) :
    ‖(1:ℂ)/(n:ℂ) ^ s‖ = (1:ℝ)/(n:ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
    simp [Complex.zero_cpow hs0]
  · have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast h
    have hcast : (n:ℂ) = ((n:ℝ):ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hn s, hs]
    norm_num

theorem hR : (∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2) = π ^ 2 / 6 := by
  have hcast : ((∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 : ℝ) : ℂ) = ((π:ℂ) ^ 2 / 6) := by
    rw [Complex.ofReal_tsum]
    calc ∑' a : ℕ, ↑((1:ℝ) / (a:ℝ) ^ 2) = ∑' a : ℕ, (1:ℂ) / (a:ℂ) ^ (2:ℂ) := by
          refine tsum_congr fun n => ?_
          push_cast
          rw [Complex.cpow_two]
      _ = ((π:ℂ) ^ 2 / 6) := hc2
  have h2 : ((∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 : ℝ) : ℂ) = ((π ^ 2 / 6 : ℝ) : ℂ) := by
    rw [hcast]
    push_cast
    ring
  exact Complex.ofReal_inj.mp h2

theorem norm_zeta_two_le_l {s : ℂ} (hs : s.re = 2) : ‖riemannZeta s‖ ≤ π ^ 2 / 6 := by
  have h1 : 1 < s.re := by rw [hs]; norm_num
  rw [zeta_eq_tsum_one_div_nat_cpow h1]
  have hsr : Summable fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have hnorm : Summable fun n : ℕ => ‖(1:ℂ) / (n:ℂ) ^ s‖ :=
    hsr.congr fun n => (norm_inv_cpow_two hs).symm
  have hsum_eq : (∑' n : ℕ, ‖(1:ℂ) / (n:ℂ) ^ s‖) = (∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2) :=
    tsum_congr fun n => norm_inv_cpow_two hs
  calc ‖∑' n : ℕ, (1:ℂ) / (n:ℂ) ^ s‖ ≤ ∑' n : ℕ, ‖(1:ℂ) / (n:ℂ) ^ s‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 := hsum_eq
    _ = π ^ 2 / 6 := hR

theorem zetaF_center_lt_l (T : ℝ) : ‖zetaF (2 + T * I)‖ < Bz T := by
  have hne : (2 : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [C1.1.2.2.2.2.2 (2 + T * I) hne, norm_mul]
  have h1 : ‖(2 : ℂ) + T * I - 1‖ ≤ 1 + |T| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp; norm_num
  have h2 := norm_zeta_two_le_l (s := 2 + T * I) (by simp)
  have hpi := Real.pi_lt_d4
  have h3 : π ^ 2 / 6 ≤ 1.65 := by nlinarith [Real.pi_pos]
  have hB := Bz_ge_l T
  have hT0 := abs_nonneg T
  have h4 : (1 + |T|) * 1.65 < 4e5 * (|T| + 22) ^ 3 := by nlinarith [sq_nonneg (|T| + 22)]
  calc ‖(2 : ℂ) + T * I - 1‖ * ‖riemannZeta (2 + T * I)‖ ≤ (1 + |T|) * 1.65 :=
        mul_le_mul h1 (h2.trans h3) (norm_nonneg _) (by positivity)
    _ < _ := by linarith

theorem log_Bz_le_l (T : ℝ) : Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * |T| := by
  have hT0 := abs_nonneg T
  have e : Bz T / 0.355 = (4e5 / 0.355) * (|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2) := by
    unfold Bz; ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow]
  have h1 : Real.log (4e5 / 0.355) ≤ 13.94 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e13 : Real.exp 13.94 = Real.exp 1 ^ 13 * Real.exp 0.94 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h094 : 2.5588 ≤ Real.exp 0.94 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.94) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    rw [e13]
    have : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) h.le 13
    nlinarith [pow_pos (Real.exp_pos 1) 13]
  have h2 : Real.log (|T| + 22) ≤ Real.log 22 + |T| / 22 := by
    have : Real.log (|T| + 22) - Real.log 22 ≤ |T| / 22 := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (|T| + 22) / 22 by positivity)
      linarith [show (|T| + 22) / 22 - 1 = |T| / 22 by ring]
    linarith
  have h22 : Real.log 22 ≤ 3.0911 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e3 : Real.exp 3.0911 = Real.exp 1 ^ 3 * Real.exp 0.0911 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h09 : 1.09537 ≤ Real.exp 0.0911 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0911) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    rw [e3]
    have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
    nlinarith [pow_pos (Real.exp_pos 1) 3]
  have hpi := Real.pi_lt_d4
  push_cast
  nlinarith

theorem solution :
    (∀ T : ℝ, 1 ≤ Bz T) ∧
      (∀ T T' : ℝ, |T| ≤ |T'| → Bz T ≤ Bz T') ∧
      (∀ T : ℝ, Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * |T|) ∧
      (∀ T : ℝ, ‖zetaF (2 + T * I)‖ < Bz T) := by
  refine ⟨one_le_Bz_l, ?_, ?_, ?_⟩
  · intro T T' h; exact Bz_mono_l h
  · intro T; exact log_Bz_le_l T
  · intro T; exact zetaF_center_lt_l T
