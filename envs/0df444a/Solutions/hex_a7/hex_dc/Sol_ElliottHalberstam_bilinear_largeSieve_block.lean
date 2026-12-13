-- Prove2me | solution 1 for ElliottHalberstam.bilinear_largeSieve_block
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:30:24.981247+00:00
-- url     : https://prove2.me/submissions/6cec48b3-d18e-4499-a42f-46dce697588c

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling
import Theorems.hex_81.hex_5b.Thm_ElliottHalberstam_decoupleConst_le
import Theorems.hex_17.hex_6d.Thm_ElliottHalberstam_bilinear_largeSieve_coupled

section
open Finset

namespace ElliottHalberstam

/-- A sum over `0 ≤ k ≤ n` of a function vanishing at `0` is a sum over `1 ≤ k ≤ n`. -/
theorem sum_range_succ_eq_sum_Ioc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (hf : f 0 = 0)
    (n : ℕ) : ∑ k ∈ range (n + 1), f k = ∑ k ∈ Ioc 0 n, f k := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), hf, zero_add]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [mem_Ico, mem_Ioc]; omega

/-- A sum over `d ≤ 2M` restricted to `d > M` is a sum over the dyadic block `M < d ≤ 2M`. -/
theorem sum_range_ite_eq_sum_Ioc {R : Type*} [AddCommMonoid R] (f : ℕ → R) (M : ℕ) :
    ∑ d ∈ range (2 * M + 1), (if M < d then f d else 0) = ∑ d ∈ Ioc M (2 * M), f d := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext d; simp only [mem_filter, mem_range, mem_Ioc]; omega

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) {M : ℕ} (hM : 1 ≤ M) (N : ℕ)
    (α β : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ Ioc M (2 * M), α d * χ (d : ZMod q) *
            ∑ k ∈ Ioc 0 (N / d), β k * χ (k : ZMod q)‖ ≤
      (2 + Real.log ((N / M + 1 : ℕ) : ℝ)) *
        (√(4 * ((2 * M + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4) *
          √(4 * ((N / M + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4) *
          (√(∑ d ∈ Ioc M (2 * M), ‖α d‖ ^ 2) * √(∑ k ∈ Ioc 0 (N / M), ‖β k‖ ^ 2))) := by
  set a : ℕ → ℂ := fun d ↦ if M < d then α d else 0 with ha
  set b : ℕ → ℂ := fun k ↦ if k = 0 then 0 else β k with hb
  set K : ℕ → ℕ := fun d ↦ min (N / d) (N / M) with hKdef
  have hK : ∀ d, K d < N / M + 1 := fun d ↦ Nat.lt_succ_of_le (min_le_right _ _)
  have h := bilinear_largeSieve_coupled hQ (2 * M + 1) (N / M + 1) a b K hK
  have hsq_a : ∑ d ∈ range (2 * M + 1), ‖a d‖ ^ 2 = ∑ d ∈ Ioc M (2 * M), ‖α d‖ ^ 2 := by
    rw [← sum_range_ite_eq_sum_Ioc]
    refine sum_congr rfl fun d _ ↦ ?_
    simp only [ha]; split_ifs <;> simp
  have hsq_b : ∑ k ∈ range (N / M + 1), ‖b k‖ ^ 2 = ∑ k ∈ Ioc 0 (N / M), ‖β k‖ ^ 2 := by
    rw [sum_range_succ_eq_sum_Ioc _ (by simp [hb])]
    refine sum_congr rfl fun k hk ↦ ?_
    have : k ≠ 0 := by have := (mem_Ioc.1 hk).1; omega
    simp only [hb, if_neg this]
  have hinner : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ∑ d ∈ range (2 * M + 1), a d * χ (d : ZMod q) *
          ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q) =
        ∑ d ∈ Ioc M (2 * M), α d * χ (d : ZMod q) *
          ∑ k ∈ Ioc 0 (N / d), β k * χ (k : ZMod q) := by
    intro q χ
    rw [← sum_range_ite_eq_sum_Ioc]
    refine sum_congr rfl fun d _ ↦ ?_
    by_cases hd : M < d
    · have hKd : K d = N / d := min_eq_left (Nat.div_le_div_left hd.le (by omega))
      rw [if_pos hd, hKd, sum_range_succ_eq_sum_Ioc _ (by simp [hb])]
      simp only [ha, if_pos hd]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have : k ≠ 0 := by have := (mem_Ioc.1 hk).1; omega
      simp only [hb, if_neg this]
    · simp [ha, hd]
  simp_rw [hinner] at h
  rw [hsq_a, hsq_b] at h
  refine h.trans (mul_le_mul_of_nonneg_right decoupleConst_le (by positivity))
