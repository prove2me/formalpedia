-- Prove2me | solution 1 for ThreePrimes.R_le_of_no_prime_triple
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:24:09.027078+00:00
-- url     : https://prove2.me/submissions/c7e3b99b-9a4b-45a0-be8d-9278985f1df1

import Mathlib
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction
import Theorems.hex_c7.hex_24.Thm_ThreePrimes_card_properPrimePow_le
import Theorems.hex_5f.hex_a1.Thm_ThreePrimes_sum_triple_first_le

section
open Finset ArithmeticFunction Filter Asymptotics

namespace ThreePrimes

theorem vonMangoldt_le_log_of_le {n N : ℕ} (hn : n ≤ N) : Λ n ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [ArithmeticFunction.map_zero]
    exact Real.log_natCast_nonneg N
  · exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn))

end ThreePrimes
end

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes
theorem solution (N : ℕ)
    (h : ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N) :
    R N ≤ 3 * ((Nat.sqrt N * Nat.log 2 N : ℕ) * N) * Real.log N ^ 3 := by
  set L := Real.log N
  have hL : 0 ≤ L := Real.log_natCast_nonneg N
  set P := ProperPrimePow
  -- pointwise bound
  have hpt : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ c ∈ Icc 1 N,
      (if a + b + c = N then Λ a * Λ b * Λ c else 0) ≤
        L ^ 3 * ((if a + b + c = N ∧ P a then (1 : ℝ) else 0) +
          (if b + a + c = N ∧ P b then (1 : ℝ) else 0) +
          (if c + a + b = N ∧ P c then (1 : ℝ) else 0)) := by
    intro a ha b hb c hc
    simp only [mem_Icc] at ha hb hc
    have hnn : 0 ≤ (if a + b + c = N ∧ P a then (1 : ℝ) else 0) +
        (if b + a + c = N ∧ P b then (1 : ℝ) else 0) +
        (if c + a + b = N ∧ P c then (1 : ℝ) else 0) := by
      positivity
    by_cases hs : a + b + c = N
    · rw [if_pos hs]
      by_cases hz : Λ a = 0 ∨ Λ b = 0 ∨ Λ c = 0
      · have : Λ a * Λ b * Λ c = 0 := by
          rcases hz with h | h | h <;> simp [h]
        rw [this]
        positivity
      · push Not at hz
        obtain ⟨hza, hzb, hzc⟩ := hz
        have hpa := vonMangoldt_ne_zero_iff.1 hza
        have hpb := vonMangoldt_ne_zero_iff.1 hzb
        have hpc := vonMangoldt_ne_zero_iff.1 hzc
        have hone : 1 ≤ (if a + b + c = N ∧ P a then (1 : ℝ) else 0) +
            (if b + a + c = N ∧ P b then (1 : ℝ) else 0) +
            (if c + a + b = N ∧ P c then (1 : ℝ) else 0) := by
          by_cases hA : P a
          · have e1 : (if a + b + c = N ∧ P a then (1 : ℝ) else 0) = 1 := if_pos ⟨hs, hA⟩
            have : 0 ≤ (if b + a + c = N ∧ P b then (1 : ℝ) else 0) := by positivity
            have : 0 ≤ (if c + a + b = N ∧ P c then (1 : ℝ) else 0) := by positivity
            linarith
          by_cases hB : P b
          · have e1 : (if b + a + c = N ∧ P b then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨by omega, hB⟩
            have : 0 ≤ (if a + b + c = N ∧ P a then (1 : ℝ) else 0) := by positivity
            have : 0 ≤ (if c + a + b = N ∧ P c then (1 : ℝ) else 0) := by positivity
            linarith
          by_cases hC : P c
          · have e1 : (if c + a + b = N ∧ P c then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨by omega, hC⟩
            have : 0 ≤ (if a + b + c = N ∧ P a then (1 : ℝ) else 0) := by positivity
            have : 0 ≤ (if b + a + c = N ∧ P b then (1 : ℝ) else 0) := by positivity
            linarith
          exfalso
          simp only [P, ProperPrimePow, not_and, not_not] at hA hB hC
          exact h ⟨a, b, c, hA hpa, hB hpb, hC hpc, hs⟩
        have h1 : Λ a ≤ L := vonMangoldt_le_log_of_le ha.2
        have h2 : Λ b ≤ L := vonMangoldt_le_log_of_le hb.2
        have h3 : Λ c ≤ L := vonMangoldt_le_log_of_le hc.2
        have h0a := (vonMangoldt_nonneg : 0 ≤ Λ a)
        have h0b := (vonMangoldt_nonneg : 0 ≤ Λ b)
        have h0c := (vonMangoldt_nonneg : 0 ≤ Λ c)
        calc Λ a * Λ b * Λ c ≤ L * L * L := by
              apply mul_le_mul (mul_le_mul h1 h2 h0b hL) h3 h0c (mul_nonneg hL hL)
          _ = L ^ 3 * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)
    · rw [if_neg hs]
      positivity
  have hA := sum_triple_first_le N P
  -- the second and third families, after reordering the sums
  have hB : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      (if b + a + c = N ∧ P b then (1 : ℝ) else 0) ≤ ((Icc 1 N).filter P).card * N := by
    rw [sum_comm]
    exact sum_triple_first_le N P
  have hC : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      (if c + a + b = N ∧ P c then (1 : ℝ) else 0) ≤ ((Icc 1 N).filter P).card * N := by
    simp_rw [sum_comm (s := Icc 1 N) (t := Icc 1 N)
      (f := fun b c ↦ if c + _ + b = N ∧ P c then (1 : ℝ) else 0)]
    rw [sum_comm]
    exact sum_triple_first_le N P
  have hcard : (((Icc 1 N).filter P).card : ℝ) ≤ (Nat.sqrt N * Nat.log 2 N : ℕ) := by
    exact_mod_cast card_properPrimePow_le N
  calc R N ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        L ^ 3 * ((if a + b + c = N ∧ P a then (1 : ℝ) else 0) +
          (if b + a + c = N ∧ P b then (1 : ℝ) else 0) +
          (if c + a + b = N ∧ P c then (1 : ℝ) else 0)) :=
        sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ sum_le_sum fun c hc ↦ hpt a ha b hb c hc
    _ = L ^ 3 * ((∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
            (if a + b + c = N ∧ P a then (1 : ℝ) else 0)) +
          (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
            (if b + a + c = N ∧ P b then (1 : ℝ) else 0)) +
          (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
            (if c + a + b = N ∧ P c then (1 : ℝ) else 0))) := by
        simp only [mul_sum, ← sum_add_distrib, mul_add]
    _ ≤ L ^ 3 * (3 * (((Icc 1 N).filter P).card * N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ L ^ 3 * (3 * ((Nat.sqrt N * Nat.log 2 N : ℕ) * N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (0 : ℝ) ≤ N := by positivity
        nlinarith
    _ = _ := by ring
