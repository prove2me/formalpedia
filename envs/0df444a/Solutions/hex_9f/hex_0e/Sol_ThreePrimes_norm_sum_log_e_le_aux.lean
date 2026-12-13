-- Prove2me | solution 1 for ThreePrimes.norm_sum_log_e_le_aux
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:19:43.122126+00:00
-- url     : https://prove2.me/submissions/a5609483-dd69-4c4d-85fb-4cc4f2195a72

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_4e.hex_d1.Thm_ElliottHalberstam_norm_sum_mul_le_abel_aux

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem e_eq_eC (x : ℝ) : e x = eC x := by
  simp only [e, eC]
  congr 1
  push_cast
  ring

end ThreePrimes
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution (X : ℕ) (β : ℝ) {B : ℝ}
    (hB : ∀ m, m ≤ X + 1 → ‖∑ n ∈ range m, eC (n * β)‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ ≤ B * (2 * Real.log (X + 1)) := by
  have h0 : ∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β) =
      ∑ n ∈ Ico 0 (X + 1), eC (n * β) * ((Real.log n : ℝ) : ℂ) := by
    have hI : Ioc 0 X = (Ico 0 (X + 1)).erase 0 := by ext n; simp; omega
    rw [hI, sum_erase _ (by simp)]
    exact sum_congr rfl fun n _ ↦ by rw [e_eq_eC]; ring
  rw [h0]
  have := norm_sum_mul_le_abel_aux (fun n ↦ eC (n * β)) (fun n ↦ ((Real.log n : ℝ) : ℂ)) B 0
    (X + 1) (by omega) (fun m _ hm ↦ by rw [← range_eq_Ico]; exact hB m hm)
  refine this.trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega))
  apply mul_le_mul_of_nonneg_left _ hB0
  have htel : ∑ n ∈ Ico 0 (X + 1), ‖((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
      ((Real.log (n : ℝ) : ℝ) : ℂ)‖ = Real.log ((X + 1 : ℕ) : ℝ) := by
    rw [← range_eq_Ico]
    have : ∀ n ∈ range (X + 1), ‖((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
        ((Real.log (n : ℝ) : ℝ) : ℂ)‖ =
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      intro n _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (0 : ℝ) < n := by exact_mod_cast hn
        exact sub_nonneg.2 (Real.log_le_log this (by push_cast; linarith))
    rw [sum_congr rfl this, sum_range_sub (fun n ↦ Real.log (n : ℝ))]
    simp
  simp only [Nat.cast_add, Nat.cast_one] at htel ⊢
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by
    have : (0 : ℝ) ≤ X := by positivity
    linarith))]
  convert le_of_eq (show Real.log (X + 1) + Real.log (X + 1) = 2 * Real.log (X + 1) by ring)
    using 2
