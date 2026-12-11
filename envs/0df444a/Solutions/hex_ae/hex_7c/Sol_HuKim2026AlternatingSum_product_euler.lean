-- Prove2me | solution 1 for HuKim2026AlternatingSum.product_euler
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:02:08.206661+00:00
-- url     : https://prove2.me/submissions/38208f53-d941-4110-a816-c3fdff03dc95

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_35.hex_c3.Thm_HuKim2026AlternatingSum_intertwine
import Mathlib

open Polynomial HuKim2026AlternatingSum

namespace HuKimProductEulerAux

theorem eps_add (a : ℚ) (p q : ℚ[X]) : eps a (p + q) = eps a p + eps a q := by
  unfold eps
  exact Polynomial.sum_add_index p q _ (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _)

theorem eps_monomial (a : ℚ) (n : ℕ) (c : ℚ) :
    eps a (monomial n c) = c * (euler n).eval a := by
  unfold eps
  exact Polynomial.sum_monomial_index c _ (zero_mul _)

theorem eps_zero (a : ℚ) : eps a 0 = 0 := by
  unfold eps
  exact Polynomial.sum_zero_index _

theorem eps_sum (a : ℚ) (s : Finset ℕ) (g : ℕ → ℚ[X]) :
    eps a (∑ i ∈ s, g i) = ∑ i ∈ s, eps a (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [eps_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, eps_add, ih]

theorem half_two : C (1 / 2 : ℚ) * 2 = 1 := by
  rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]
  norm_num

theorem avg_prod (n : ℕ) :
    avg (X ^ n * (X - 1) ^ n : ℚ[X]) =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => Even (n + i)),
        monomial (n + i) (n.choose i : ℚ) := by
  have hshift : shift (X ^ n * (X - 1) ^ n : ℚ[X]) = X ^ n * (X + 1) ^ n := by
    unfold shift
    simp [mul_comm]
  unfold avg
  rw [hshift, ← mul_add, sub_eq_add_neg, add_pow, add_pow, ← Finset.sum_add_distrib,
    Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  split_ifs with hpar
  · have hev : Even (n - i) := by
      rcases hpar with ⟨k, hk⟩
      exact ⟨k - i, by omega⟩
    rw [hev.neg_one_pow, one_pow, ← C_mul_X_pow_eq_monomial, pow_add, map_natCast]
    linear_combination (X ^ n * X ^ i * (n.choose i : ℚ[X])) * half_two
  · have hodd : Odd (n - i) := by
      rcases Nat.not_even_iff_odd.mp hpar with ⟨k, hk⟩
      exact ⟨k - i, by omega⟩
    rw [hodd.neg_one_pow, one_pow]
    ring

end HuKimProductEulerAux

open HuKimProductEulerAux

theorem solution (n : ℕ) (_hn : 1 ≤ n) (a : ℚ) :
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => Even (n + i)),
        (n.choose i : ℚ) * (euler (n + i)).eval a =
      a ^ n * (a - 1) ^ n := by
  have h1 := (intertwine a (X ^ n * (X - 1) ^ n) 0).1
  rw [avg_prod, eps_sum] at h1
  simp only [eps_monomial] at h1
  rw [h1]
  simp
