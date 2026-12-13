-- Prove2me | solution 1 for ThreePrimes.sum_Icc_sF_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:20:46.017596+00:00
-- url     : https://prove2.me/submissions/6212818e-8415-4943-a519-89488a0dd646

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem invTot3_apply (n : ℕ) : invTot3 n = ((n.totient : ℝ) ^ 3)⁻¹ := rfl

theorem sF_apply (N q : ℕ) :
    sF N q = (μ q : ℝ) * (gDiv N * (μ : ArithmeticFunction ℝ)) q * ((q.totient : ℝ) ^ 3)⁻¹ := by
  simp [sF, pmul_apply, invTot3_apply]

end ThreePrimes
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (N P : ℕ) :
    ∑ q ∈ Icc 1 P, sF N q =
      ∑ t ∈ (primesLE P).powerset.filter (fun t ↦ ∏ p ∈ t, p ≤ P), sF N (∏ p ∈ t, p) := by
  symm
  refine sum_bij_ne_zero (fun t _ _ ↦ ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht _
    simp only [mem_filter, mem_powerset] at ht
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 ?_, ht.2⟩
    rw [prod_ne_zero_iff]
    intro p hp
    exact (mem_filter.1 (ht.1 hp)).2.ne_zero
  · intro t₁ h₁ _ t₂ h₂ _ heq
    simp only [mem_filter, mem_powerset, primesLE] at h₁ h₂
    have hp1 : ∀ p ∈ t₁, p.Prime := fun p hp ↦ (mem_filter.1 (h₁.1 hp)).2
    have hp2 : ∀ p ∈ t₂, p.Prime := fun p hp ↦ (mem_filter.1 (h₂.1 hp)).2
    rw [← Nat.primeFactors_prod hp1, ← Nat.primeFactors_prod hp2, heq]
  · intro q hq hne
    have hsq : Squarefree q := by
      refine moebius_ne_zero_iff_squarefree.1 fun h ↦ hne ?_
      rw [sF_apply]; simp [h]
    refine ⟨q.primeFactors, ?_, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    · simp only [mem_filter, mem_powerset]
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · have hq' := mem_Icc.1 hq
        simp only [primesLE, mem_filter, mem_Icc]
        exact ⟨⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
          (Nat.le_of_mem_primeFactors hp).trans hq'.2⟩, Nat.prime_of_mem_primeFactors hp⟩
      · rw [Nat.prod_primeFactors_of_squarefree hsq]; exact (mem_Icc.1 hq).2
    · rw [Nat.prod_primeFactors_of_squarefree hsq]
      intro h; exact hne h
  · intro t _ _; rfl
