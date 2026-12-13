-- Prove2me | solution 1 for ThreePrimes.typeII_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:30:54.952679+00:00
-- url     : https://prove2.me/submissions/c0d35e19-9157-46b0-b8b0-d458e59e324b

import Mathlib
import Definitions.hex_51.hex_c1.Def_TP_ThreePrimes_TypeII
import Theorems.hex_5a.hex_a9.Thm_ThreePrimes_sum_normSq_inner_eq
import Theorems.hex_6c.hex_b4.Thm_ThreePrimes_sum_norm_innerII_le

open Finset Complex ElliottHalberstam
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N M₁ M₂ : ℕ) (hM1 : 1 ≤ M₁) {A B : ℝ}
    (am b : ℕ → ℂ) (ha : ∀ m, ‖am m‖ ≤ A) (hb : ∀ k, ‖b k‖ ≤ B) :
    ‖∑ m ∈ Ioc M₁ M₂, am m * ∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
      ((M₂ - M₁ : ℕ) * A ^ 2) * (B ^ 2 * (N / M₁ : ℕ) * ((4 * (N / M₁ : ℕ) / q + 1) *
        (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q))))) := by
  set K := N / M₁
  set X : ℕ → ℂ := fun m ↦ ∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α) with hX
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  -- Cauchy–Schwarz
  have hcs : ‖∑ m ∈ Ioc M₁ M₂, am m * X m‖ ^ 2 ≤
      (∑ m ∈ Ioc M₁ M₂, ‖am m‖ ^ 2) * ∑ m ∈ Ioc M₁ M₂, ‖X m‖ ^ 2 := by
    have h1 : ‖∑ m ∈ Ioc M₁ M₂, am m * X m‖ ≤ ∑ m ∈ Ioc M₁ M₂, ‖am m‖ * ‖X m‖ :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun m _ ↦ norm_mul _ _))
    have h2 := sum_mul_sq_le_sq_mul_sq (Ioc M₁ M₂) (fun m ↦ ‖am m‖) (fun m ↦ ‖X m‖)
    have h0 : 0 ≤ ‖∑ m ∈ Ioc M₁ M₂, am m * X m‖ := norm_nonneg _
    nlinarith
  have hasum : ∑ m ∈ Ioc M₁ M₂, ‖am m‖ ^ 2 ≤ (M₂ - M₁ : ℕ) * A ^ 2 := by
    calc ∑ m ∈ Ioc M₁ M₂, ‖am m‖ ^ 2 ≤ ∑ _m ∈ Ioc M₁ M₂, A ^ 2 :=
          sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (ha m) 2
      _ = (M₂ - M₁ : ℕ) * A ^ 2 := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hXsum : ∑ m ∈ Ioc M₁ M₂, ‖X m‖ ^ 2 ≤ B ^ 2 * K * ((4 * K / q + 1) *
      (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q)))) := by
    have heq := sum_normSq_inner_eq α N M₁ M₂ hM1 b
    have hnorm : ∑ m ∈ Ioc M₁ M₂, ‖X m‖ ^ 2 =
        ‖∑ k ∈ Ioc 0 K, ∑ k' ∈ Ioc 0 K, b k * (starRingEnd ℂ) (b k') *
          innerII α N M₁ M₂ k k'‖ := by
      rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm]
    calc _ ≤ ∑ k ∈ Ioc 0 K, ∑ k' ∈ Ioc 0 K, B ^ 2 * ‖innerII α N M₁ M₂ k k'‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun k' _ ↦ ?_)
          rw [norm_mul, norm_mul, RCLike.norm_conj, sq]
          gcongr
          · exact hb k
          · exact hb k'
      _ = ∑ k ∈ Ioc 0 K, B ^ 2 * ∑ k' ∈ Ioc 0 K, ‖innerII α N M₁ M₂ k k'‖ := by
          simp_rw [mul_sum]
      _ ≤ ∑ _k ∈ Ioc 0 K, B ^ 2 * ((4 * K / q + 1) *
            (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q)))) := by
          refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_norm_innerII_le hq hcop hα N M₁ M₂ K k (mem_Ioc.1 hk).1
      _ = B ^ 2 * K * ((4 * K / q + 1) *
            (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q)))) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]; ring
  refine hcs.trans ?_
  exact mul_le_mul hasum hXsum (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
