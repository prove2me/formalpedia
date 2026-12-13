-- Prove2me | solution 1 for ThreePrimes.parseval
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:07.04271+00:00
-- url     : https://prove2.me/submissions/a16065f8-5888-4f28-8a56-ecae162000f8

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_36.hex_72.Thm_ThreePrimes_sum_e_int_mul_div
import Theorems.hex_ed.hex_7f.Thm_ThreePrimes_dvd_iff_eq_zero_of_abs_lt

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  simp only [e, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, ofReal_neg]
  ring

end ThreePrimes
end

open Finset Complex ArithmeticFunction
open ThreePrimes
theorem solution {N M : ℕ} (hM : N < M) :
    ∑ j ∈ range M, ‖S N (j / M)‖ ^ 2 = M * ∑ n ∈ Icc 1 N, Λ n ^ 2 := by
  have hM0 : 0 < M := by omega
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [← Complex.ofReal_pow, hsq]
  have hS : ∀ j : ℕ, S N (j / M) * (starRingEnd ℂ) (S N (j / M)) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        ((Λ m * Λ n : ℝ) : ℂ) * e (((m - n : ℤ) : ℝ) * j / M) := by
    intro j
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
    have : (((m - n : ℤ) : ℝ) * j / M) = m * (j / M) + -(n * (j / M)) := by
      push_cast
      ring
    rw [this, e_add, e_neg]
    push_cast
    ring
  simp_rw [hS]
  rw [sum_comm]
  simp_rw [sum_comm (s := range M) (γ := ℕ)]
  simp_rw [← mul_sum]
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hinner : ∀ n ∈ Icc 1 N, ((Λ m * Λ n : ℝ) : ℂ) *
      ∑ j ∈ range M, e (((m - n : ℤ) : ℝ) * j / M) =
        if n = m then (M : ℂ) * ((Λ m ^ 2 : ℝ) : ℂ) else 0 := by
    intro n hn
    simp only [mem_Icc] at hm hn
    have := sum_e_int_mul_div hM0 (m - n : ℤ)
    push_cast at this ⊢
    rw [this]
    have habs : |((m : ℤ) - n)| < M := by
      rw [abs_lt]
      constructor <;> omega
    by_cases h : n = m
    · subst h
      simp only [sub_self, dvd_zero, if_true]
      ring
    · have : ¬ (M : ℤ) ∣ (m : ℤ) - n := by
        rw [dvd_iff_eq_zero_of_abs_lt habs]; omega
      simp [this, h]
  rw [sum_congr rfl hinner, sum_ite_eq' (Icc 1 N) m, if_pos hm]
