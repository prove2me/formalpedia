-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a389343
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T13:07:34.163651+00:00
-- url     : https://prove2.me/submissions/e03c58d3-eae9-4e1e-a81a-ff28b358eb10

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib
import Definitions.hex_24.hex_cb.Def_Sublemma_Rem_oeis_a389343

set_option autoImplicit false

open Problem

/-! The cube-root filter picks out the partitions of colour weight divisible by three.
Only the first `n + 1` terms of each geometric factor affect its degree `n` coefficient. -/

namespace OMA.P389343

open PowerSeries Finset Problem

noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma primitive : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

lemma ω3 : ω ^ 3 = 1 := primitive.pow_eq_one

lemma ωsum : 1 + ω + ω ^ 2 = 0 := by
  simpa [sum_range_succ, add_assoc] using primitive.geom_sum_eq_zero (by norm_num)

lemma filt (s : ℕ) : 1 + ω ^ s + (ω ^ 2) ^ s = if s % 3 = 0 then 3 else 0 := by
  rw [← pow_mul, Nat.mul_comm 2 s, pow_mul, ← pow_eq_pow_of_modEq (Nat.mod_modEq s 3) ω3]
  have h := Nat.mod_lt s (by decide : 0 < 3)
  interval_cases s % 3 <;> norm_num <;> first | exact ωsum | linear_combination ωsum + ω * ω3

abbrev PS := PowerSeries ℂ

/-- Truncation of a geometric factor. -/
lemma geom (n j : ℕ) (z : ℂ) : (X : PS) ^ (n + 1) ∣
    (∑ k : Fin (n + 1), (C z * X ^ (j + 1) : PS) ^ k.val) - (1 - C z * X ^ (j + 1))⁻¹ := by
  let y : PS := C z * X ^ (j + 1)
  change _ ∣ (∑ k : Fin (n + 1), y ^ k.val) - (1 - y)⁻¹
  rw [Fin.sum_univ_eq_sum_range]
  have hc : constantCoeff (1 - y) ≠ 0 := by simp [y, pow_succ]
  have e := (eq_mul_inv_iff_mul_eq hc).2 (geom_sum_mul_neg y (n + 1))
  rw [e, sub_mul, one_mul, sub_sub_cancel_left, dvd_neg]
  apply Dvd.dvd.mul_right
  exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [y, pow_succ])) _

/-- Transport the product through the quotient by the truncation ideal. -/
lemma prod_dvd {ι : Type*} [Fintype ι] (r : PS) (f g : ι → PS) (h : ∀ i, r ∣ f i - g i) :
    r ∣ (∏ i, f i) - ∏ i, g i := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at *
  simpa only [map_prod] using prod_congr rfl (fun i _ => h i)

noncomputable def F (n : ℕ) (z : ℂ) : PS :=
  ∏ j : Fin n, ∏ c : Fin 3, ∑ k : Fin (n + 1), (C (z ^ c.val) * X ^ (j.val + 1)) ^ k.val

noncomputable def G (n : ℕ) (z : ℂ) : PS :=
  ∏ j : Fin n, ∏ c : Fin 3, (1 - C (z ^ c.val) * X ^ (j.val + 1))⁻¹

lemma coeff_eq (n : ℕ) (z : ℂ) : coeff n (F n z) = coeff n (G n z) := by
  have hd : (X : PS) ^ (n + 1) ∣ F n z - G n z :=
    prod_dvd _ _ _ fun j => prod_dvd _ _ _ fun c => geom n j.val _
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)

lemma expand (n : ℕ) (z : ℂ) : coeff n (F n z) =
    ∑ m : Fin n → Fin 3 → Fin (n + 1),
      if (∑ j : Fin n, ∑ c : Fin 3, (j.val + 1) * (m j c).val) = n then
        z ^ (∑ j : Fin n, ∑ c : Fin 3, c.val * (m j c).val) else 0 := by
  simp only [F, Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_pow, ← map_pow, ← pow_mul, prod_mul_distrib, ← map_prod,
    prod_pow_eq_pow_sum, coeff_C_mul_X_pow, eq_comm]

lemma three_factors (z : ℂ) (h1 : 1 + z + z ^ 2 = 0) (h3 : z ^ 3 = 1) (Y : PS) :
    ∏ c : Fin 3, (1 - C (z ^ c.val) * Y) = 1 - Y ^ 3 := by
  simp [Fin.prod_univ_three, map_pow]
  have e := congrArg (C : ℂ → PS) h1
  have d := congrArg (C : ℂ → PS) h3
  simp only [map_add, map_one, map_pow, map_zero] at e d
  linear_combination (-Y + C z * Y ^ 2) * e - Y ^ 3 * d

lemma G_prim (n : ℕ) (z : ℂ) (h1 : 1 + z + z ^ 2 = 0) (h3 : z ^ 3 = 1) :
    G n z = ∏ j ∈ range n, (1 - (X : PS) ^ (3 * (j + 1)))⁻¹ := by
  rw [prod_range, G]
  refine prod_congr rfl fun j _ => ?_
  rw [eq_inv_iff_mul_eq_one (by simp [Nat.mul_comm 3, pow_mul, pow_succ]),
    Nat.mul_comm 3, pow_mul, ← three_factors z h1 h3, ← prod_mul_distrib]
  exact prod_eq_one fun c _ => PowerSeries.inv_mul_cancel _ (by simp [pow_succ])

lemma G_one (n : ℕ) : G n 1 = ∏ j ∈ range n, ((1 - (X : PS) ^ (j + 1))⁻¹) ^ 3 := by
  rw [prod_range, G]
  simp

end OMA.P389343

open OMA.P389343 PowerSeries Finset Problem in
theorem solution : ∀ n : ℕ,
    (a n : ℂ) = (1 / 3 : ℂ) * PowerSeries.coeff n
      ((∏ j ∈ Finset.range n, ((1 - (PowerSeries.X : PowerSeries ℂ) ^ (j + 1))⁻¹) ^ 3) +
       2 * (∏ j ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ (3 * (j + 1)))⁻¹)) := by
  intro n
  have hs : 3 * (a n : ℂ) = coeff n (F n 1) + coeff n (F n ω) + coeff n (F n (ω ^ 2)) := by
    simp only [expand, ← sum_add_distrib, a, natCast_card_filter, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> simp_all [filt]
  simp only [coeff_eq, G_one, G_prim n ω ωsum ω3,
    G_prim n (ω ^ 2) (by linear_combination ωsum + ω * ω3)
      (by rw [← pow_mul, Nat.mul_comm, pow_mul, ω3, one_pow])] at hs
  rw [map_add, two_mul, map_add]
  linear_combination (1 / 3 : ℂ) * hs
