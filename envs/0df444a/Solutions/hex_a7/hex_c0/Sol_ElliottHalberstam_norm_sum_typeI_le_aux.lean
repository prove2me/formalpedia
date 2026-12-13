-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_typeI_le_aux
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:18:46.317728+00:00
-- url     : https://prove2.me/submissions/c39dc299-3b08-4874-8b27-ae0ca53f2de7

import Mathlib
import Definitions.hex_7e.hex_84.Def_EH_TypeI
import Theorems.hex_d7.hex_6b.Thm_ElliottHalberstam_norm_sum_char_Ico_add_le
import Theorems.hex_17.hex_53.Thm_ElliottHalberstam_norm_sum_twist_mul_le

section
open Finset

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- The sum of a non-principal character over any interval `[a, b)` is at most `q` in absolute
value. -/
theorem norm_sum_char_Ico_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, χ (n : ZMod q)‖ ≤ q := by
  by_cases hab : a ≤ b
  · have h := norm_sum_char_Ico_add_le hχ a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    exact Nat.cast_nonneg q

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

variable {q : ℕ}

/-- `|∑_{m ≤ K} χ(m)| ≤ q` for a non-principal character, written with `ζ`. -/
theorem norm_sum_zeta_twist_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (K : ℕ) :
    ‖∑ m ∈ Ioc 0 K, (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ q := by
  have h := norm_sum_char_Ico_le hχ 1 (K + 1)
  have hIoc : Ioc 0 K = Ico 1 (K + 1) := by
    ext m; simp only [mem_Ioc, mem_Ico]; omega
  rw [hIoc]
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun m hm ↦ ?_)) h
  have hm0 : m ≠ 0 := by have := (mem_Ico.1 hm).1; omega
  simp [hm0]

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}
theorem solution [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U V N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ ≤
      U * (q * ∑ e ∈ Ioc 0 V, Λ e) := by
  have hψ : 0 ≤ ∑ e ∈ Ioc 0 V, Λ e := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hinner : ∀ K, ‖∑ m ∈ Ioc 0 K, ((low Λ V * (ζ : ArithmeticFunction ℝ)) m : ℂ) *
      χ (m : ZMod q)‖ ≤ q * ∑ e ∈ Ioc 0 V, Λ e := by
    intro K
    refine (norm_sum_twist_mul_le χ (low Λ V) _ K (norm_sum_zeta_twist_le hχ)).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
    calc ∑ d ∈ Ioc 0 K, |low Λ V d|
        = ∑ d ∈ (Ioc 0 K).filter (· ≤ V), Λ d := by
          rw [sum_filter]
          refine sum_congr rfl fun d _ ↦ ?_
          rw [low_apply]
          split_ifs
          · exact abs_of_nonneg vonMangoldt_nonneg
          · exact abs_zero
      _ ≤ ∑ e ∈ Ioc 0 V, Λ e :=
          sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
            simp only [mem_filter, mem_Ioc] at hd ⊢; omega) fun _ _ _ ↦ vonMangoldt_nonneg
  rw [mul_assoc]
  refine (norm_sum_twist_mul_le χ _ _ N hinner).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg q) hψ)
  calc ∑ d ∈ Ioc 0 N, |low (μ : ArithmeticFunction ℝ) U d|
      ≤ ∑ d ∈ Ioc 0 N, (if d ≤ U then (1 : ℝ) else 0) := by
        refine sum_le_sum fun d _ ↦ ?_
        rw [low_apply]
        split_ifs
        · have h1 : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          simpa using h1
        · simp
    _ = ((Ioc 0 N).filter (· ≤ U)).card := by rw [sum_boole]
    _ ≤ U := by
        have : ((Ioc 0 N).filter (· ≤ U)).card ≤ (Ioc 0 U).card :=
          card_le_card fun d hd ↦ by
            simp only [mem_filter, mem_Ioc] at hd ⊢; omega
        rw [Nat.card_Ioc] at this
        exact_mod_cast this
