-- Prove2me | solution 1 for ThreePrimes.abs_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:29:52.158394+00:00
-- url     : https://prove2.me/submissions/61d7c791-1aee-433d-b173-41b6056edc0a

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries
import Theorems.hex_29.hex_0e.Thm_ThreePrimes_sq_sF_prod_mul_le
import Theorems.hex_86.hex_e9.Thm_ThreePrimes_sum_inv_mul_sqrt_le

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (N P : ℕ) (hP : 1 ≤ P) :
    |∑ t ∈ (primesLE P).powerset.filter (fun t ↦ ¬ ∏ p ∈ t, p ≤ P), sF N (∏ p ∈ t, p)| ≤
      8 / Real.sqrt P := by
  set A := (primesLE P).powerset.filter (fun t ↦ ¬ ∏ p ∈ t, p ≤ P)
  set K := ∏ p ∈ primesLE P, p
  have hprime : ∀ t ∈ A, ∀ p ∈ t, p.Prime := fun t ht p hp ↦
    (mem_filter.1 ((mem_powerset.1 (mem_filter.1 ht).1) hp)).2
  have hinj : Set.InjOn (fun t : Finset ℕ ↦ ∏ p ∈ t, p) A := by
    intro t₁ h₁ t₂ h₂ heq
    rw [← Nat.primeFactors_prod (hprime t₁ h₁), ← Nat.primeFactors_prod (hprime t₂ h₂)]
    exact congrArg Nat.primeFactors heq
  have hmaps : A.image (fun t : Finset ℕ ↦ ∏ p ∈ t, p) ⊆ Ioc P K := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hq
    have ht' := mem_filter.1 ht
    refine mem_Ioc.2 ⟨by omega, ?_⟩
    exact Nat.le_of_dvd (prod_pos fun p hp ↦ (mem_filter.1 hp).2.pos)
      (prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 ht'.1))
  have hpt : ∀ t ∈ A, |sF N (∏ p ∈ t, p)| ≤
      4 * (1 / (((∏ p ∈ t, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ))) := by
    intro t ht
    have h16 := sq_sF_prod_mul_le N t (hprime t ht)
    set q : ℝ := ((∏ p ∈ t, p : ℕ) : ℝ)
    have hq : 0 < q := by
      simp only [q]; exact_mod_cast prod_pos fun p hp ↦ (hprime t ht p hp).pos
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    rw [show (4 : ℝ) * (1 / (q * Real.sqrt q)) = 4 / (q * Real.sqrt q) by ring,
      le_div_iff₀ (by positivity)]
    have : (|sF N (∏ p ∈ t, p)| * (q * Real.sqrt q)) ^ 2 ≤ 4 ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, hsq]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 this
  have s1 := abs_sum_le_sum_abs (fun t ↦ sF N (∏ p ∈ t, p)) A
  have s2 : ∑ t ∈ A, |sF N (∏ p ∈ t, p)| ≤
      ∑ t ∈ A, 4 * (1 / (((∏ p ∈ t, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ))) :=
    sum_le_sum hpt
  have s3 : ∑ t ∈ A, 4 * (1 / (((∏ p ∈ t, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ))) =
      ∑ q ∈ A.image (fun t : Finset ℕ ↦ ∏ p ∈ t, p), 4 * (1 / ((q : ℝ) * Real.sqrt q)) :=
    (sum_image (f := fun q : ℕ ↦ 4 * (1 / ((q : ℝ) * Real.sqrt q))) hinj).symm
  have s4 : ∑ q ∈ A.image (fun t : Finset ℕ ↦ ∏ p ∈ t, p), 4 * (1 / ((q : ℝ) * Real.sqrt q)) ≤
      ∑ q ∈ Ioc P K, 4 * (1 / ((q : ℝ) * Real.sqrt q)) :=
    sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity
  have s5 : ∑ q ∈ Ioc P K, 4 * (1 / ((q : ℝ) * Real.sqrt q)) =
      4 * ∑ q ∈ Ioc P K, 1 / ((q : ℝ) * Real.sqrt q) := (mul_sum _ _ _).symm
  have s6 := sum_inv_mul_sqrt_le P hP K
  refine s1.trans (s2.trans ?_)
  rw [s3]
  refine s4.trans ?_
  rw [s5]
  exact (mul_le_mul_of_nonneg_left s6 (by norm_num)).trans_eq (by ring)
