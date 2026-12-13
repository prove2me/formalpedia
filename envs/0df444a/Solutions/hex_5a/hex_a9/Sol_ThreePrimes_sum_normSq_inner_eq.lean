-- Prove2me | solution 1 for ThreePrimes.sum_normSq_inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:19:43.471283+00:00
-- url     : https://prove2.me/submissions/e40bd813-6efb-4138-ab12-7343921a14f0

import Mathlib
import Definitions.hex_51.hex_c1.Def_TP_ThreePrimes_TypeII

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

open Finset Complex ElliottHalberstam
open ThreePrimes
theorem solution (α : ℝ) (N M₁ M₂ : ℕ) (hM1 : 1 ≤ M₁) (b : ℕ → ℂ) :
    ((∑ m ∈ Ioc M₁ M₂, ‖∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Ioc 0 (N / M₁), ∑ k' ∈ Ioc 0 (N / M₁),
        b k * (starRingEnd ℂ) (b k') * innerII α N M₁ M₂ k k' := by
  set K := N / M₁
  -- extend each inner sum to `k ≤ K`
  have hext : ∀ m ∈ Ioc M₁ M₂, ∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α) =
      ∑ k ∈ Ioc 0 K, if m * k ≤ N then b k * e (((m * k : ℕ) : ℝ) * α) else 0 := by
    intro m hm
    simp only [mem_Ioc] at hm
    have hm0 : 0 < m := by omega
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext k
    simp only [mem_filter, mem_Ioc]
    have hdiv : N / m ≤ K := Nat.div_le_div_left hm.1.le (by omega)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.trans hdiv⟩, ?_⟩
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).1 h2
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le hm0).2 (by rw [mul_comm]; exact h2)⟩
  rw [sum_congr rfl (fun m hm ↦ by rw [hext m hm])]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp_rw [hsq, map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun k' hk' ↦ ?_
  simp only [mem_Ioc] at hk hk'
  rw [innerII, mul_sum, sum_filter]
  refine sum_congr rfl fun m _ ↦ ?_
  have he : e (((m * k : ℕ) : ℝ) * α) * (starRingEnd ℂ) (e (((m * k' : ℕ) : ℝ) * α)) =
      e (m * (α * ((k : ℝ) - k'))) := by
    rw [← e_neg, ← e_add]
    congr 1
    push_cast
    ring
  by_cases h1 : m * k ≤ N <;> by_cases h2 : m * k' ≤ N <;>
    simp only [h1, h2, if_true, if_false, and_self, and_true, and_false,
      map_zero, mul_zero, zero_mul, map_mul]
  rw [← he]
  ring
