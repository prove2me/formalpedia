-- Prove2me | solution 2 for GRH.fixed_modulus_square_root_log_saving_and_quadratic_factorial_moebius_moments
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T01:22:13.347361+00:00
-- url     : https://prove2.me/submissions/77bc5be1-67bb-48e2-b489-10bac670df6e

import Theorems.hex_b0.hex_89.Thm_GRH_centered_moebius_vinogradov_korobov_saving_below_three_fifths
import Mathlib.NumberTheory.LSeries.DirichletContinuation

open Finset

theorem solution (q : ℕ) [NeZero q] :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧
      (∀ (χ : DirichletCharacter ℂ q) (N : ℕ),
        Real.exp (c * GRH.LogMoments.radius N) *
          ‖∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.moebius n : ℂ)‖ ≤
            K * ((N : ℝ) + 1)) ∧
      (∀ (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| *
        Real.exp (c * GRH.LogMoments.radius N) ≤ K * ((N : ℝ) + 1)) ∧
      ∀ a : ZMod q, (∀ k : ℕ, 0 ≤ GRH.LogMoments.moment q a k ∧
        GRH.LogMoments.moment q a k ≤ K * ((2 * k).factorial : ℝ) / (c ^ 2) ^ k) ∧
        ∀ t : ℝ, 0 < t → t < c ^ 2 → Summable (fun k : ℕ =>
          GRH.LogMoments.moment q a k * t ^ k / ((2 * k).factorial : ℝ)) := by
  obtain ⟨c, hc, K, hK, htwist, hcenter, hmom⟩ :=
    GRH.centered_moebius_vinogradov_korobov_saving_below_three_fifths
      q (11 / 20) (by norm_num) (by norm_num)
  have weight_le (N : ℕ) : Real.exp (c * GRH.LogMoments.radius N) ≤
      Real.exp (c * (1 + Real.log ((N : ℝ) + 1)) ^ (11 / 20 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc.le
    unfold GRH.LogMoments.radius GRH.LogarithmicMoebius.scale
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) N])]
    · norm_num
  have order_le (k : ℕ) : ⌈(k : ℝ) / (11 / 20 : ℝ)⌉₊ ≤ 2 * k := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [div_le_iff₀ (by norm_num : 0 < (11 / 20 : ℝ))]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have factorial_le (k : ℕ) :
      ((⌈(k : ℝ) / (11 / 20 : ℝ)⌉₊).factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (order_le k)
  refine ⟨c, hc, K, hK, ?_, ?_, ?_⟩
  · intro χ N
    exact (mul_le_mul_of_nonneg_right (weight_le N) (norm_nonneg _)).trans (htwist χ N)
  · intro a N
    exact (mul_le_mul_of_nonneg_left (weight_le N) (abs_nonneg _)).trans (hcenter a N)
  · intro a
    obtain ⟨hcoeff, hsum⟩ := hmom a
    refine ⟨?_, ?_⟩
    · intro k
      exact ⟨(hcoeff k).1, (hcoeff k).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (factorial_le k) hK) (by positivity))⟩
    · intro t ht htc
      refine Summable.of_nonneg_of_le ?_ ?_ (hsum t ht htc)
      · intro k
        exact div_nonneg (mul_nonneg (hcoeff k).1 (pow_nonneg ht.le _)) (by positivity)
      · intro k
        apply div_le_div_of_nonneg_left (mul_nonneg (hcoeff k).1 (pow_nonneg ht.le _))
        · exact_mod_cast Nat.factorial_pos _
        · exact factorial_le k
