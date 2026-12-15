-- Prove2me | solution 1 for ElliottHalberstam.primitiveEnergy_sieve
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:24:21.273449+00:00
-- url     : https://prove2.me/submissions/78fcd8a7-8233-4a4f-b992-f9ace89fb012

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal
import Theorems.hex_e3.hex_35.Thm_ElliottHalberstam_largeSieve_characters

section
open Finset

namespace ElliottHalberstam

/-- A sum over `0 ≤ k ≤ n` of a function vanishing at `0` is a sum over `1 ≤ k ≤ n`. -/
theorem sum_range_succ_eq_sum_Ioc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (hf : f 0 = 0)
    (n : ℕ) : ∑ k ∈ range (n + 1), f k = ∑ k ∈ Ioc 0 n, f k := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), hf, zero_add]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [mem_Ico, mem_Ioc]; omega

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Icc 1 Q, (d : ℝ) / d.totient * primitiveEnergy x d ≤
      (8 * x + 5 * (Q : ℝ) ^ 2) * (x * Real.log x ^ 2) := by
  let N := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hN : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  let a := fun n : ℕ ↦ (Λ n : ℂ)
  have he (d : ℕ) (χ : DirichletCharacter ℂ d) :
      psiChar x χ = ∑ n ∈ range (N + 1), a n * χ ((0 + n : ℤ) : ZMod d) := by
    rw [sum_range_succ_eq_sum_Ioc _ (by simp [a])]
    simp [a, N, psiChar]
  have ha : ∑ n ∈ range (N + 1), ‖a n‖ ^ 2 ≤ x * Real.log x ^ 2 := by
    rw [sum_range_succ_eq_sum_Ioc _ (by simp [a])]
    calc
      _ ≤ ∑ _n ∈ Ioc 0 N, Real.log x ^ 2 := by
        refine sum_le_sum fun n hn ↦ ?_
        obtain ⟨hn₀, hnN⟩ := mem_Ioc.mp hn
        rw [show a n = (Λ n : ℂ) from rfl, Complex.norm_real,
          Real.norm_of_nonneg vonMangoldt_nonneg]
        exact pow_le_pow_left₀ vonMangoldt_nonneg (vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn₀) ((Nat.cast_le.mpr hnN).trans hN))) _
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
        exact mul_le_mul_of_nonneg_right hN (sq_nonneg _)
  unfold primitiveEnergy
  simp_rw [he]
  refine (largeSieve_characters hQ 0 (N + 1) a).trans ?_
  refine mul_le_mul ?_ ha (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  push_cast
  linarith
