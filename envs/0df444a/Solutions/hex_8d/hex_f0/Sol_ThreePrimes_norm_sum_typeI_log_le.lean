-- Prove2me | solution 1 for ThreePrimes.norm_sum_typeI_log_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:27:16.375829+00:00
-- url     : https://prove2.me/submissions/3fb9977b-b840-4903-8207-23d8261367ec

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov
import Theorems.hex_9f.hex_0e.Thm_ThreePrimes_norm_sum_log_e_le_aux
import Theorems.hex_1e.hex_7b.Thm_ThreePrimes_norm_sum_log_e_mul_distInt_le
import Theorems.hex_07.hex_a2.Thm_ThreePrimes_sum_conv_mul_weight
import Theorems.hex_9f.hex_0d.Thm_ThreePrimes_sum_typeI_le

section
open Finset

namespace ElliottHalberstam

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem norm_sum_log_e_le (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ ≤ (X + 1) * (2 * Real.log (X + 1)) := by
  refine norm_sum_log_e_le_aux X β (fun m hm ↦ ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_eC, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast hm

end ThreePrimes
end

section
open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

theorem e_mul_comm (m k : ℕ) (α : ℝ) : e (((m * k : ℕ) : ℝ) * α) = e (k * (α * m)) := by
  congr 1
  push_cast
  ring

theorem norm_moebius_le_one (m : ℕ) : ‖((μ : ArithmeticFunction ℝ) m : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, intCoe_apply]
  exact_mod_cast abs_moebius_le_one

end ThreePrimes
end

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} (hN : 1 ≤ N) (hU : U ≤ N) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) * e (n * α)‖ ≤
      4 * Real.log (N + 1) * TI q N U := by
  have hlogN : 0 < Real.log (N + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  set G : ℕ → ℝ := fun m ↦ ‖∑ k ∈ Ioc 0 (N / m), (Real.log k : ℂ) * e (k * (α * m))‖ with hG
  rw [sum_conv_mul_weight]
  have h1 : ‖∑ m ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
      ∑ k ∈ Ioc 0 (N / m), ((log k : ℝ) : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖ ≤
        ∑ m ∈ Ioc 0 U, G m := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Ioc 0 N, ‖((low (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
          ∑ k ∈ Ioc 0 (N / m), ((log k : ℝ) : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖
        ≤ ∑ m ∈ Ioc 0 N, if m ≤ U then G m else 0 := by
          refine sum_le_sum fun m _ ↦ ?_
          rw [norm_mul, low_apply]
          simp only [log_apply, e_mul_comm]
          split_ifs
          · exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one m)
          · simp
      _ = ∑ m ∈ Ioc 0 U, G m := by
          rw [← sum_filter]
          congr 1
          ext m
          simp only [mem_filter, mem_Ioc]
          omega
  refine h1.trans ?_
  apply sum_typeI_le hq hcop hα (by positivity) G
  · intro m hm
    simp only [mem_Ioc] at hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm.2.trans hU
    have hX : ((N / m : ℕ) : ℝ) ≤ N / m := Nat.cast_div_le
    have hX1 : ((N / m : ℕ) : ℝ) + 1 ≤ 2 * (N / m) := by
      have : (1 : ℝ) ≤ N / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    have hXN : ((N / m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N m
    have hlog : Real.log ((N / m : ℕ) + 1) ≤ Real.log (N + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log ((N / m : ℕ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ (N / m : ℕ) := by positivity
      linarith)
    calc G m ≤ ((N / m : ℕ) + 1) * (2 * Real.log ((N / m : ℕ) + 1)) := norm_sum_log_e_le _ _
      _ ≤ (2 * (N / m)) * (2 * Real.log (N + 1)) := by gcongr
      _ = 4 * Real.log (N + 1) * (N / m) := by ring
  · intro m hm
    simp only [mem_Ioc] at hm
    have hXN : ((N / m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N m
    have hlog : Real.log ((N / m : ℕ) + 1) ≤ Real.log (N + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have := norm_sum_log_e_mul_distInt_le (N / m) (α * m)
    have h0 : 0 ≤ G m * distInt (α * m) := mul_nonneg (norm_nonneg _) (distInt_nonneg _)
    calc G m * distInt (α * m) ≤ Real.log (N + 1) := by nlinarith
      _ ≤ 4 * Real.log (N + 1) := by linarith
