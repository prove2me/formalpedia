-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_typeI_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:06.512384+00:00
-- url     : https://prove2.me/submissions/70cef159-c8f8-403c-a81e-bf19ce16ed55

import Mathlib
import Definitions.hex_7e.hex_84.Def_EH_TypeI
import Theorems.hex_cd.hex_48.Thm_ElliottHalberstam_norm_sum_char_mul_log_le
import Theorems.hex_41.hex_bd.Thm_ElliottHalberstam_twist_mul

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

variable {q : ℕ}

/-- `∑_{n ≤ N} (f * g)(n) χ(n) = ∑_{d ≤ N} f(d) χ(d) ∑_{m ≤ N/d} g(m) χ(m)`. -/
theorem sum_twist_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * χ (n : ZMod q) =
      ∑ d ∈ Ioc 0 N, ((f d : ℂ) * χ (d : ZMod q)) *
        ∑ m ∈ Ioc 0 (N / d), (g m : ℂ) * χ (m : ZMod q) := by
  have h := sum_Ioc_mul_eq_sum_sum (twist χ f) (twist χ g) N
  rw [← twist_mul] at h
  simpa using h

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}
theorem solution [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * log) n : ℂ) * χ (n : ZMod q)‖ ≤
      U * (q * Real.log N) := by
  rw [sum_twist_mul]
  have hinner : ∀ d ∈ Ioc 0 N,
      ‖∑ m ∈ Ioc 0 (N / d), ((log m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ q * Real.log N := by
    intro d hd
    have h := norm_sum_char_mul_log_le hχ (N / d)
    have hIoc : Ioc 0 (N / d) = Ico 1 (N / d + 1) := by
      ext m; simp only [mem_Ioc, mem_Ico]; omega
    rw [hIoc]
    have hcomm : ∑ m ∈ Ico 1 (N / d + 1), ((log m : ℝ) : ℂ) * χ (m : ZMod q) =
        ∑ m ∈ Ico 1 (N / d + 1), χ (m : ZMod q) * (Real.log m : ℂ) :=
      sum_congr rfl fun m _ ↦ by rw [log_apply, mul_comm]
    rw [hcomm]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
    rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
    · rw [h0]; simpa using Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.div_le_self N d)
  have hB : 0 ≤ (q : ℝ) * Real.log N :=
    mul_nonneg (Nat.cast_nonneg q) (Real.log_natCast_nonneg N)
  calc ‖∑ d ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q)) *
          ∑ m ∈ Ioc 0 (N / d), ((log m : ℝ) : ℂ) * χ (m : ZMod q)‖
      ≤ ∑ d ∈ Ioc 0 N, (if d ≤ U then (1 : ℝ) else 0) * (q * Real.log N) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul ?_ (hinner d hd) (norm_nonneg _) (by positivity)
        rw [norm_mul, low_apply]
        by_cases hdU : d ≤ U
        · rw [if_pos hdU, if_pos hdU, Complex.norm_real]
          have h1 : ‖((μ d : ℤ) : ℝ)‖ ≤ 1 := by
            rw [Real.norm_eq_abs]; exact_mod_cast abs_moebius_le_one
          simpa using mul_le_mul h1 (χ.norm_le_one _) (norm_nonneg _) zero_le_one
        · simp [hdU]
    _ = ((Ioc 0 N).filter (· ≤ U)).card * (q * Real.log N) := by
        rw [← sum_mul, sum_boole]
    _ ≤ U * (q * Real.log N) := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        have : ((Ioc 0 N).filter (· ≤ U)).card ≤ (Ioc 0 U).card :=
          card_le_card fun d hd ↦ by
            simp only [mem_filter, mem_Ioc] at hd ⊢; omega
        rw [Nat.card_Ioc] at this
        exact_mod_cast this
