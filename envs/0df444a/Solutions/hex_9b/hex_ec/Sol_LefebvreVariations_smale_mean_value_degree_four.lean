-- Prove2me | solution 1 for LefebvreVariations.smale_mean_value_degree_four
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-30T13:48:25.19664+00:00
-- url     : https://prove2.me/submissions/bafde3db-9db2-4894-9b9e-b54fcd681170

import Mathlib

set_option autoImplicit false

open Polynomial

namespace SmaleAux

theorem min3 (a b c : ℝ) : (a ≤ b ∧ a ≤ c) ∨ (b ≤ a ∧ b ≤ c) ∨ (c ≤ a ∧ c ≤ b) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;>
    rcases le_total b c with h3 | h3 <;>
    first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- The bound on the bracket: for `‖w1‖ ≤ ‖w2‖, ‖w3‖`. -/
theorem bracket (w1 w2 w3 : ℂ) (h12 : ‖w1‖ ≤ ‖w2‖) (h13 : ‖w1‖ ≤ ‖w3‖) :
    ‖-(1 / 3) * w1 ^ 2 + 2 / 3 * (w1 * w2) + 2 / 3 * (w1 * w3) - 2 * (w2 * w3)‖ ≤
      11 / 3 * (‖w2‖ * ‖w3‖) := by
  have a0 : 0 ≤ ‖w1‖ := norm_nonneg _
  have b0 : 0 ≤ ‖w2‖ := norm_nonneg _
  have c0 : 0 ≤ ‖w3‖ := norm_nonneg _
  have n1 : ‖-(1 / 3 : ℂ) * w1 ^ 2‖ = 1 / 3 * ‖w1‖ ^ 2 := by
    rw [norm_mul, norm_pow]
    norm_num
  have n2 : ‖(2 / 3 : ℂ) * (w1 * w2)‖ = 2 / 3 * (‖w1‖ * ‖w2‖) := by
    rw [norm_mul, norm_mul]
    norm_num
  have n3 : ‖(2 / 3 : ℂ) * (w1 * w3)‖ = 2 / 3 * (‖w1‖ * ‖w3‖) := by
    rw [norm_mul, norm_mul]
    norm_num
  have n4 : ‖(2 : ℂ) * (w2 * w3)‖ = 2 * (‖w2‖ * ‖w3‖) := by
    rw [norm_mul, norm_mul]
    norm_num
  have t1 := norm_sub_le (-(1 / 3 : ℂ) * w1 ^ 2 + 2 / 3 * (w1 * w2) + 2 / 3 * (w1 * w3))
    (2 * (w2 * w3))
  have t2 := norm_add_le (-(1 / 3 : ℂ) * w1 ^ 2 + 2 / 3 * (w1 * w2)) (2 / 3 * (w1 * w3))
  have t3 := norm_add_le (-(1 / 3 : ℂ) * w1 ^ 2) (2 / 3 * (w1 * w2))
  rw [n1, n2] at t3
  rw [n3] at t2
  rw [n4] at t1
  have p1 : ‖w1‖ ^ 2 ≤ ‖w2‖ * ‖w3‖ := by
    rw [pow_two]
    exact mul_le_mul h12 h13 a0 b0
  have p2 : ‖w1‖ * ‖w2‖ ≤ ‖w2‖ * ‖w3‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h13 b0
  have p3 : ‖w1‖ * ‖w3‖ ≤ ‖w2‖ * ‖w3‖ := mul_le_mul_of_nonneg_right h12 c0
  linarith

/-- The mean value inequality at the critical point nearest to `z`. -/
theorem core (P : ℂ[X]) (m c1 c2 c3 z : ℂ)
    (hR : ∀ x : ℂ, P.derivative.eval x = m * (x - c1) * (x - c2) * (x - c3))
    (h12 : ‖c1 - z‖ ≤ ‖c2 - z‖) (h13 : ‖c1 - z‖ ≤ ‖c3 - z‖) :
    ‖(P.eval z - P.eval c1) / (z - c1)‖ ≤ ‖P.derivative.eval z‖ := by
  by_cases hc : z - c1 = 0
  · rw [hc, div_zero, norm_zero]
    exact norm_nonneg _
  -- an explicit antiderivative
  set A : ℂ[X] := C (m / 4) * ((X - C z) ^ 4
      - C (4 / 3 * ((c1 - z) + (c2 - z) + (c3 - z))) * (X - C z) ^ 3
      + C (2 * ((c1 - z) * (c2 - z) + (c1 - z) * (c3 - z) + (c2 - z) * (c3 - z))) * (X - C z) ^ 2
      - C (4 * ((c1 - z) * (c2 - z) * (c3 - z))) * (X - C z)) with hA
  have hAd : derivative A = derivative P := by
    apply Polynomial.funext
    intro x
    rw [hR x, hA]
    simp [derivative_mul, derivative_pow]
    ring
  have hconst : P - A = C ((P - A).coeff 0) := by
    apply eq_C_of_derivative_eq_zero
    rw [derivative_sub, hAd, sub_self]
  have hev : ∀ x : ℂ, P.eval x = A.eval x + (P - A).coeff 0 := by
    intro x
    have h := congrArg (eval x) hconst
    rw [eval_sub, eval_C] at h
    linear_combination h
  have hAz : A.eval z = 0 := by
    rw [hA]
    simp
  have hAc : A.eval c1 = m / 4 * ((c1 - z) ^ 2 *
      (-(1 / 3) * (c1 - z) ^ 2 + 2 / 3 * ((c1 - z) * (c2 - z)) + 2 / 3 * ((c1 - z) * (c3 - z))
        - 2 * ((c2 - z) * (c3 - z)))) := by
    rw [hA]
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X]
    ring
  have hq : (P.eval z - P.eval c1) / (z - c1) = m / 4 * ((c1 - z) *
      (-(1 / 3) * (c1 - z) ^ 2 + 2 / 3 * ((c1 - z) * (c2 - z)) + 2 / 3 * ((c1 - z) * (c3 - z))
        - 2 * ((c2 - z) * (c3 - z)))) := by
    rw [div_eq_iff hc, hev z, hev c1, hAz, hAc]
    ring
  have hb := bracket (c1 - z) (c2 - z) (c3 - z) h12 h13
  rw [hq, hR z, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4, norm_sub_rev z c1, norm_sub_rev z c2, norm_sub_rev z c3]
  have m0 : 0 ≤ ‖m‖ := norm_nonneg _
  have a0 : 0 ≤ ‖c1 - z‖ := norm_nonneg _
  have bc0 : 0 ≤ ‖c2 - z‖ * ‖c3 - z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb' : ‖-(1 / 3) * (c1 - z) ^ 2 + 2 / 3 * ((c1 - z) * (c2 - z))
      + 2 / 3 * ((c1 - z) * (c3 - z)) - 2 * ((c2 - z) * (c3 - z))‖ ≤
      4 * (‖c2 - z‖ * ‖c3 - z‖) := by linarith
  calc ‖m‖ / 4 * (‖c1 - z‖ * ‖-(1 / 3) * (c1 - z) ^ 2 + 2 / 3 * ((c1 - z) * (c2 - z))
          + 2 / 3 * ((c1 - z) * (c3 - z)) - 2 * ((c2 - z) * (c3 - z))‖)
      ≤ ‖m‖ / 4 * (‖c1 - z‖ * (4 * (‖c2 - z‖ * ‖c3 - z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' a0) (by positivity)
    _ = ‖m‖ * ‖c1 - z‖ * ‖c2 - z‖ * ‖c3 - z‖ := by ring

end SmaleAux

open SmaleAux in
theorem solution (P : ℂ[X]) (hP : P.natDegree = 4) (z : ℂ)
    (_hz : P.derivative.eval z ≠ 0) :
    ∃ c : ℂ, P.derivative.eval c = 0 ∧
      ‖(P.eval z - P.eval c) / (z - c)‖ ≤ ‖P.derivative.eval z‖ := by
  have hdeg : (derivative P).natDegree = 3 := by
    rw [natDegree_derivative, hP]
  have hsplit := IsAlgClosed.splits (derivative P)
  have hcard : Multiset.card (derivative P).roots = 3 := by
    rw [← hsplit.natDegree_eq_card_roots, hdeg]
  obtain ⟨c1, c2, c3, h3⟩ := Multiset.card_eq_three.1 hcard
  obtain ⟨m, hm⟩ : ∃ m : ℂ, m = (derivative P).leadingCoeff := ⟨_, rfl⟩
  have hprod := hsplit.eq_prod_roots
  rw [h3, ← hm] at hprod
  have hR : ∀ x : ℂ, P.derivative.eval x = m * (x - c1) * (x - c2) * (x - c3) := by
    intro x
    rw [hprod]
    simp
    ring
  rcases min3 ‖c1 - z‖ ‖c2 - z‖ ‖c3 - z‖ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨c1, ?_, core P m c1 c2 c3 z hR h1 h2⟩
    rw [hR]
    ring
  · refine ⟨c2, ?_, core P m c2 c1 c3 z (fun x => by rw [hR x]; ring) h1 h2⟩
    rw [hR]
    ring
  · refine ⟨c3, ?_, core P m c3 c1 c2 z (fun x => by rw [hR x]; ring) h1 h2⟩
    rw [hR]
    ring


