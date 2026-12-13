-- Prove2me | solution 1 for ElliottHalberstam.varianceBDH_le_primSq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:09:05.0369+00:00
-- url     : https://prove2.me/submissions/96a76a35-7748-42cb-ae2c-d75bee108d67

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_c8.hex_1e.Thm_ElliottHalberstam_sum_ne_one_le_sum_divisors
import Theorems.hex_2e.hex_bb.Thm_ElliottHalberstam_sum_units_sq_le
import Theorems.hex_65.hex_c6.Thm_ElliottHalberstam_sum_divisors_weight_le_prime
import Theorems.hex_57.hex_a3.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le_sq

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical

theorem primSq_nonneg (x : ℝ) (d : ℕ) : 0 ≤ primSq x d :=
  sum_nonneg fun _ _ ↦ by positivity

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    varianceBDH x Q ≤
      2 * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
          ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * primSq x d +
        18 * Real.log x ^ 4 * Q := by
  have hq : ∀ q ∈ Icc 1 Q, ∑ a ∈ range q with Nat.Coprime a q,
      (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      2 * (((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, primSq x d) +
        18 * Real.log x ^ 4 := by
    intro q hq
    have hq' := mem_Icc.1 hq
    have : NeZero q := ⟨by omega⟩
    refine (sum_units_sq_le x).trans ?_
    have hG := sum_ne_one_le_sum_divisors (q := q) (fun s : CharPair ↦ ‖psiChar x s.2‖ ^ 2)
      fun _ ↦ by positivity
    have hT := sum_vonMangoldt_not_coprime_le_sq hx hq'.1
      ((Nat.cast_le.2 hq'.2).trans hQ)
    have hT0 : 0 ≤ ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n :=
      sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
      exact hG
    · have := pow_le_pow_left₀ hT0 hT 2
      nlinarith
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (sum_divisors_weight_le_prime Q _ (primSq_nonneg x)) (by norm_num)) (le_of_eq ?_)
  simp; ring
