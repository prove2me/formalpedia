-- Prove2me | solution 1 for UntelegraphableEnc.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:00:09.033848+00:00
-- url     : https://prove2.me/submissions/4a955d5a-55ee-484b-94af-21f71e433e84

import Mathlib
import Definitions.hex_b0.hex_61.Def_UntelegraphableEnc_Attacks

set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexOrder

open UntelegraphableEnc

namespace L14Aux

open Polynomial

lemma bern_eval (n ν : ℕ) (p : ℝ) :
    (bernsteinPolynomial ℝ n ν).eval p = (n.choose ν : ℝ) * p ^ ν * (1 - p) ^ (n - ν) := by
  simp [bernsteinPolynomial]

/-- The majority polynomial for `2k+1` rounds. -/
noncomputable def Bodd (k : ℕ) : ℝ[X] :=
  ∑ ν ∈ Finset.range (k + 1), bernsteinPolynomial ℝ (2 * k + 1) (k + 1 + ν)

/-- The majority polynomial (ties broken by a fair coin) for `2k+2` rounds. -/
noncomputable def Beven (k : ℕ) : ℝ[X] :=
  ∑ ν ∈ Finset.range (k + 1), bernsteinPolynomial ℝ (2 * k + 2) (k + 2 + ν) +
    Polynomial.C (1 / 2 : ℝ) * bernsteinPolynomial ℝ (2 * k + 2) (k + 1)

lemma majorityWin_odd (k : ℕ) (p : ℝ) : majorityWin (2 * k + 1) p = (Bodd k).eval p := by
  unfold majorityWin Bodd
  rw [if_pos (odd_two_mul_add_one k)]
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1, eval_finsetSum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have h2 : 2 * k + 1 + 1 - (k + 1) = k + 1 := by omega
  rw [h2]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [bern_eval]

lemma majorityWin_even (k : ℕ) (p : ℝ) : majorityWin (2 * k + 2) p = (Beven k).eval p := by
  unfold majorityWin Beven
  have hodd : ¬ Odd (2 * k + 2) := by
    rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by ring⟩
  rw [if_neg hodd]
  have h1 : (2 * k + 2) / 2 + 1 = k + 2 := by omega
  have h3 : (2 * k + 2) / 2 = k + 1 := by omega
  rw [h1, h3, eval_add, eval_finsetSum, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  have h2 : 2 * k + 2 + 1 - (k + 2) = k + 1 := by omega
  rw [h2]
  congr 1
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [bern_eval]
  · rw [eval_mul, eval_C, bern_eval]
    have : 2 * k + 2 - (k + 1) = k + 1 := by omega
    rw [this, mul_pow]
    ring

lemma deriv_Bodd (k : ℕ) (ξ : ℝ) :
    (derivative (Bodd k)).eval ξ =
      (2 * k + 1 : ℝ) * ((2 * k).choose k : ℝ) * (ξ * (1 - ξ)) ^ k := by
  have hd : ∀ ν ∈ Finset.range (k + 1),
      derivative (bernsteinPolynomial ℝ (2 * k + 1) (k + 1 + ν)) =
        ((2 * k : ℕ) + 1 : ℝ[X]) * (bernsteinPolynomial ℝ (2 * k) (k + ν) -
          bernsteinPolynomial ℝ (2 * k) (k + (ν + 1))) := by
    intro ν _
    rw [show k + 1 + ν = (k + ν) + 1 by ring, show k + (ν + 1) = (k + ν) + 1 by ring]
    exact bernsteinPolynomial.derivative_succ_aux ℝ (2 * k) (k + ν)
  unfold Bodd
  rw [derivative_sum, Finset.sum_congr rfl hd, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun i => bernsteinPolynomial ℝ (2 * k) (k + i)) (k + 1)]
  simp only [add_zero]
  rw [show k + (k + 1) = 2 * k + 1 by ring,
    bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : 2 * k < 2 * k + 1), sub_zero, eval_mul,
    bern_eval]
  have e : 2 * k - k = k := by omega
  rw [e, mul_pow]
  push_cast
  simp only [eval_add, eval_mul, eval_natCast, eval_one, eval_ofNat]
  ring

lemma deriv_Beven (k : ℕ) (ξ : ℝ) :
    (derivative (Beven k)).eval ξ =
      (2 * k + 1 : ℝ) * ((2 * k).choose k : ℝ) * (ξ * (1 - ξ)) ^ k := by
  have hd : ∀ ν ∈ Finset.range (k + 1),
      derivative (bernsteinPolynomial ℝ (2 * k + 2) (k + 2 + ν)) =
        ((2 * k + 1 : ℕ) + 1 : ℝ[X]) * (bernsteinPolynomial ℝ (2 * k + 1) (k + 1 + ν) -
          bernsteinPolynomial ℝ (2 * k + 1) (k + 1 + (ν + 1))) := by
    intro ν _
    rw [show k + 2 + ν = (k + 1 + ν) + 1 by ring, show 2 * k + 2 = (2 * k + 1) + 1 by ring,
      show k + 1 + (ν + 1) = (k + 1 + ν) + 1 by ring]
    exact bernsteinPolynomial.derivative_succ_aux ℝ (2 * k + 1) (k + 1 + ν)
  have hm : derivative (bernsteinPolynomial ℝ (2 * k + 2) (k + 1)) =
      ((2 * k + 1 : ℕ) + 1 : ℝ[X]) * (bernsteinPolynomial ℝ (2 * k + 1) k -
        bernsteinPolynomial ℝ (2 * k + 1) (k + 1)) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring]
    exact bernsteinPolynomial.derivative_succ_aux ℝ (2 * k + 1) k
  unfold Beven
  rw [derivative_add, derivative_sum, Finset.sum_congr rfl hd, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun i => bernsteinPolynomial ℝ (2 * k + 1) (k + 1 + i)) (k + 1),
    derivative_mul, derivative_C, zero_mul, zero_add, hm]
  simp only [add_zero]
  rw [show k + 1 + (k + 1) = 2 * k + 2 by ring,
    bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : 2 * k + 1 < 2 * k + 2), sub_zero]
  simp only [eval_add, eval_mul, eval_sub, eval_C, bern_eval, eval_natCast, eval_one]
  have e1 : 2 * k + 1 - (k + 1) = k := by omega
  have e2 : 2 * k + 1 - k = k + 1 := by omega
  rw [e1, e2, Nat.choose_symm_half]
  have e3 : ((2 * k + 1).choose k : ℝ) * (k + 1) = (2 * k + 1) * ((2 * k).choose k) := by
    have := Nat.add_one_mul_choose_eq (2 * k) k
    rw [Nat.choose_symm_half] at this
    exact_mod_cast this.symm
  rw [mul_pow, ← e3]
  push_cast
  ring

lemma sum_upper_odd (k : ℕ) :
    ∑ ν ∈ Finset.range (k + 1), (2 * k + 1).choose (k + 1 + ν) = 4 ^ k := by
  rw [← Nat.sum_range_choose_halfway k, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have := Finset.mem_range.mp hν
  exact Nat.choose_symm_of_eq_add (by omega)

lemma Bodd_half (k : ℕ) : (Bodd k).eval (1 / 2) = 1 / 2 := by
  unfold Bodd
  rw [eval_finsetSum]
  have hterm : ∀ ν ∈ Finset.range (k + 1),
      (bernsteinPolynomial ℝ (2 * k + 1) (k + 1 + ν)).eval (1 / 2) =
        ((2 * k + 1).choose (k + 1 + ν) : ℝ) * (1 / 2) ^ (2 * k + 1) := by
    intro ν hν
    have := Finset.mem_range.mp hν
    rw [bern_eval, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      show k + 1 + ν + (2 * k + 1 - (k + 1 + ν)) = 2 * k + 1 by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hs : (∑ ν ∈ Finset.range (k + 1), ((2 * k + 1).choose (k + 1 + ν) : ℝ)) = 4 ^ k := by
    exact_mod_cast sum_upper_odd k
  rw [hs]
  rw [show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, pow_succ, ← mul_assoc,
    ← mul_pow]
  norm_num

lemma sum_upper_even (k : ℕ) :
    2 * ∑ ν ∈ Finset.range (k + 1), (2 * k + 2).choose (k + 2 + ν) + (2 * k + 2).choose (k + 1) =
      4 ^ (k + 1) := by
  have htot := Nat.sum_range_choose (2 * k + 2)
  rw [show 2 * k + 2 + 1 = (k + 1) + (k + 2) by ring, Finset.sum_range_add,
    Finset.sum_range_succ' (fun x => (2 * k + 2).choose (k + 1 + x)) (k + 1)] at htot
  have hlow : ∑ x ∈ Finset.range (k + 1), (2 * k + 2).choose x =
      ∑ ν ∈ Finset.range (k + 1), (2 * k + 2).choose (k + 2 + ν) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have := Finset.mem_range.mp hν
    exact Nat.choose_symm_of_eq_add (by omega)
  have hup : ∑ x ∈ Finset.range (k + 1), (2 * k + 2).choose (k + 1 + (x + 1)) =
      ∑ ν ∈ Finset.range (k + 1), (2 * k + 2).choose (k + 2 + ν) := by
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [show k + 1 + (ν + 1) = k + 2 + ν by ring]
  rw [hlow, hup, add_zero] at htot
  have h4' : (4 : ℕ) ^ (k + 1) = 2 ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
    norm_num
  rw [h4', ← htot]
  ring

lemma Beven_half (k : ℕ) : (Beven k).eval (1 / 2) = 1 / 2 := by
  unfold Beven
  rw [eval_add, eval_finsetSum, eval_mul, eval_C]
  have hterm : ∀ ν ∈ Finset.range (k + 1),
      (bernsteinPolynomial ℝ (2 * k + 2) (k + 2 + ν)).eval (1 / 2) =
        ((2 * k + 2).choose (k + 2 + ν) : ℝ) * (1 / 2) ^ (2 * k + 2) := by
    intro ν hν
    have := Finset.mem_range.mp hν
    rw [bern_eval, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      show k + 2 + ν + (2 * k + 2 - (k + 2 + ν)) = 2 * k + 2 by omega]
  have hmid : (bernsteinPolynomial ℝ (2 * k + 2) (k + 1)).eval (1 / 2) =
      ((2 * k + 2).choose (k + 1) : ℝ) * (1 / 2) ^ (2 * k + 2) := by
    rw [bern_eval, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      show k + 1 + (2 * k + 2 - (k + 1)) = 2 * k + 2 by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hmid]
  have hs := sum_upper_even k
  have hs' : 2 * (∑ ν ∈ Finset.range (k + 1), ((2 * k + 2).choose (k + 2 + ν) : ℝ)) +
      ((2 * k + 2).choose (k + 1) : ℝ) = 4 ^ (k + 1) := by exact_mod_cast hs
  have h4 : (4 : ℝ) ^ (k + 1) * (1 / 2) ^ (2 * k + 2) = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, ← mul_pow]; norm_num
  have h5 : (2 * (∑ ν ∈ Finset.range (k + 1), ((2 * k + 2).choose (k + 2 + ν) : ℝ)) +
      ((2 * k + 2).choose (k + 1) : ℝ)) * (1 / 2) ^ (2 * k + 2) = 1 := by rw [hs', h4]
  linear_combination (1 / 2 : ℝ) * h5

end L14Aux

namespace L14Aux

open Polynomial

lemma cb_rec (k : ℕ) :
    ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * k + 1) * ((2 * k).choose k : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h

lemma cb_upper (k : ℕ) : ((2 * k).choose k : ℝ) ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := cb_rec k
    set c := ((2 * k).choose k : ℝ) with hc
    set c' := ((2 * (k + 1)).choose (k + 1) : ℝ) with hc'
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    have h2 : c' ^ 2 * (2 * (k + 1) + 1) * ((k : ℝ) + 1) ^ 2 ≤ 16 ^ (k + 1) * ((k : ℝ) + 1) ^ 2 := by
      have e : c' ^ 2 * (2 * (k + 1) + 1) * ((k : ℝ) + 1) ^ 2 =
          (((k : ℝ) + 1) * c') ^ 2 * (2 * k + 3) := by ring
      rw [e, hrec]
      have h3 : (2 * (2 * (k : ℝ) + 1) * c) ^ 2 * (2 * k + 3) =
          4 * (2 * k + 3) * (2 * k + 1) * (c ^ 2 * (2 * k + 1)) := by ring
      rw [h3]
      have h4 : 4 * (2 * (k : ℝ) + 3) * (2 * k + 1) * (c ^ 2 * (2 * k + 1)) ≤
          4 * (2 * k + 3) * (2 * k + 1) * 16 ^ k :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have h5 : 4 * (2 * (k : ℝ) + 3) * (2 * k + 1) * 16 ^ k ≤ 16 ^ (k + 1) * ((k : ℝ) + 1) ^ 2 := by
        rw [pow_succ]
        have : (0 : ℝ) ≤ 16 ^ k := by positivity
        nlinarith
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)

lemma cb_lower (k : ℕ) (hk : 1 ≤ k) : (16 : ℝ) ^ k ≤ ((2 * k).choose k : ℝ) ^ 2 * (4 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk1 ih =>
    have hrec := cb_rec k
    set c := ((2 * k).choose k : ℝ) with hc
    set c' := ((2 * (k + 1)).choose (k + 1) : ℝ) with hc'
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    push_cast
    have h2 : 16 ^ (k + 1) * ((k : ℝ) + 1) ≤ c' ^ 2 * (4 * (k + 1)) * ((k : ℝ) + 1) := by
      have e : c' ^ 2 * (4 * ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 4 * (((k : ℝ) + 1) * c') ^ 2 := by
        ring
      rw [e, hrec]
      have h3 : 4 * (2 * (2 * (k : ℝ) + 1) * c) ^ 2 = 4 * (2 * k + 1) ^ 2 / k * (c ^ 2 * (4 * k)) := by
        field_simp
        ring
      rw [h3]
      have h4 : 4 * (2 * (k : ℝ) + 1) ^ 2 / k * 16 ^ k ≤ 4 * (2 * k + 1) ^ 2 / k * (c ^ 2 * (4 * k)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have h5 : 16 ^ (k + 1) * ((k : ℝ) + 1) ≤ 4 * (2 * (k : ℝ) + 1) ^ 2 / k * 16 ^ k := by
        rw [pow_succ, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        have e2 : (16 : ℝ) ^ k * 16 * ((k : ℝ) + 1) * k =
            4 * (2 * (k : ℝ) + 1) ^ 2 * 16 ^ k - 4 * 16 ^ k := by ring
        have : (0 : ℝ) ≤ 16 ^ k := by positivity
        linarith
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)


lemma x_upper (k : ℕ) : (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 * (2 * k + 1) ≤ 1 := by
  have hu := cb_upper k
  have h16 : (16 : ℝ) ^ k = ((4 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h16] at hu
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
  exact hu

lemma x_lower (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 * (4 * k) := by
  have hl := cb_lower k hk
  have h16 : (16 : ℝ) ^ k = ((4 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h16] at hl
  rw [div_pow, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact hl

lemma sqrt_upper (t k : ℕ) (htk : 2 * k + 1 ≤ t) (x : ℝ) (hx0 : 0 ≤ x)
    (hxU : x ^ 2 * (2 * k + 1) ≤ 1) : (2 * k + 1 : ℝ) * x ≤ Real.sqrt t := by
  have htR1 : 2 * (k : ℝ) + 1 ≤ t := by exact_mod_cast htk
  apply Real.le_sqrt_of_sq_le
  have e : ((2 * (k : ℝ) + 1) * x) ^ 2 = (2 * (k : ℝ) + 1) * (x ^ 2 * (2 * (k : ℝ) + 1)) := by ring
  have h1 : (2 * (k : ℝ) + 1) * (x ^ 2 * (2 * (k : ℝ) + 1)) ≤ (2 * (k : ℝ) + 1) * 1 :=
    mul_le_mul_of_nonneg_left hxU (by positivity)
  rw [e]
  linarith

lemma sqrt_lower (t k : ℕ) (hk1 : 1 ≤ k) (htk' : t ≤ 2 * k + 2) (x : ℝ) (hx0 : 0 ≤ x)
    (hxL : 1 ≤ x ^ 2 * (4 * k)) : (1 / 3) * Real.sqrt t ≤ (2 * k + 1 : ℝ) * x / 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have htR2 : (t : ℝ) ≤ 2 * k + 2 := by exact_mod_cast htk'
  have hsq : Real.sqrt t ≤ 3 / 2 * ((2 * k + 1 : ℝ) * x) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hA : (4 * k) * (t : ℝ) ≤ (4 * k) * (3 / 2 * ((2 * k + 1 : ℝ) * x)) ^ 2 := by
      have e : (4 * (k : ℝ)) * (3 / 2 * ((2 * k + 1 : ℝ) * x)) ^ 2 =
          9 / 4 * (2 * k + 1) ^ 2 * (x ^ 2 * (4 * k)) := by ring
      rw [e]
      have h1 : 9 / 4 * (2 * (k : ℝ) + 1) ^ 2 * 1 ≤ 9 / 4 * (2 * k + 1) ^ 2 * (x ^ 2 * (4 * k)) :=
        mul_le_mul_of_nonneg_left hxL (by positivity)
      have h2 : 4 * (k : ℝ) * t ≤ 4 * k * (2 * k + 2) :=
        mul_le_mul_of_nonneg_left htR2 (by positivity)
      have h3 : 4 * (k : ℝ) * (2 * k + 2) ≤ 9 / 4 * (2 * k + 1) ^ 2 * 1 := by nlinarith
      linarith
    exact le_of_mul_le_mul_left hA (by positivity)
  linarith

lemma deriv_upper (k : ℕ) (c y : ℝ) (hc : 0 ≤ c) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    (2 * k + 1 : ℝ) * c * y ^ k ≤ (2 * k + 1) * (c / 4 ^ k) := by
  have h : y ^ k ≤ (1 / 4) ^ k := pow_le_pow_left₀ hy0 hy1 k
  have e : (2 * k + 1 : ℝ) * (c / 4 ^ k) = (2 * k + 1) * c * (1 / 4) ^ k := by
    rw [one_div, inv_pow]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma deriv_lower (k : ℕ) (c y δ : ℝ) (hc : 0 ≤ c) (hq0 : 0 ≤ 1 / 4 - δ ^ 2)
    (hy0 : 1 / 4 - δ ^ 2 ≤ y) (hδsmall : 4 * k * δ ^ 2 ≤ 1 / 2) :
    (2 * k + 1 : ℝ) * (c / 4 ^ k) / 2 ≤ (2 * k + 1 : ℝ) * c * y ^ k := by
  have h1 : (1 / 4 - δ ^ 2) ^ k ≤ y ^ k := pow_le_pow_left₀ hq0 hy0 k
  have h2 : (1 / 4 - δ ^ 2) ^ k = (1 / 4) ^ k * (1 + (-4 * δ ^ 2)) ^ k := by
    rw [← mul_pow]; ring_nf
  have h3 : 1 + (k : ℝ) * (-4 * δ ^ 2) ≤ (1 + (-4 * δ ^ 2)) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have e3 : (k : ℝ) * (-4 * δ ^ 2) = -(4 * k * δ ^ 2) := by ring
  have h4 : (1 : ℝ) / 2 ≤ (1 + (-4 * δ ^ 2)) ^ k := by linarith
  have h5 : (1 / 4 : ℝ) ^ k / 2 ≤ y ^ k := by
    calc (1 / 4 : ℝ) ^ k / 2 = (1 / 4) ^ k * (1 / 2) := by ring
      _ ≤ (1 / 4) ^ k * (1 + (-4 * δ ^ 2)) ^ k :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (1 / 4 - δ ^ 2) ^ k := h2.symm
      _ ≤ y ^ k := h1
  have e : (2 * k + 1 : ℝ) * (c / 4 ^ k) / 2 = (2 * k + 1) * c * ((1 / 4) ^ k / 2) := by
    rw [one_div, inv_pow]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- The bounds from the derivative formula, by the mean value theorem. -/
lemma main_bounds (t k : ℕ) (hk1 : 1 ≤ k) (htk : 2 * k + 1 ≤ t) (htk' : t ≤ 2 * k + 2)
    (B : ℝ[X]) (hhalf : B.eval (1 / 2) = 1 / 2)
    (hder : ∀ ξ, (derivative B).eval ξ =
      (2 * k + 1 : ℝ) * ((2 * k).choose k : ℝ) * (ξ * (1 - ξ)) ^ k)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ2 : δ ^ 2 ≤ 1 / (4 * ((t : ℝ) - 1))) :
    1 / 2 + (1 / 3) * Real.sqrt t * δ ≤ B.eval (1 / 2 + δ) ∧
      B.eval (1 / 2 + δ) ≤ 1 / 2 + Real.sqrt t * δ := by
  rcases eq_or_lt_of_le hδ0 with h | hδpos
  · subst h
    simp only [mul_zero, add_zero]
    rw [hhalf]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (fun x => B.eval x)
    (fun x => (derivative B).eval x) (by linarith : (1 : ℝ) / 2 < 1 / 2 + δ)
    B.continuous.continuousOn (fun x _ => B.hasDerivAt x)
  have hval : B.eval (1 / 2 + δ) = 1 / 2 + (derivative B).eval ξ * δ := by
    rw [hξ, hhalf]
    field_simp
    ring
  rw [hder] at hval
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have htR1 : 2 * (k : ℝ) + 1 ≤ t := by exact_mod_cast htk
  have hc0 : (0 : ℝ) ≤ ((2 * k).choose k : ℝ) := Nat.cast_nonneg _
  have hy1 : ξ * (1 - ξ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ξ - 1 / 2)]
  have hy00 : 0 ≤ ξ * (1 - ξ) := by
    apply mul_nonneg (by linarith)
    have : δ ^ 2 ≤ 1 / 8 := by
      calc δ ^ 2 ≤ 1 / (4 * ((t : ℝ) - 1)) := hδ2
        _ ≤ 1 / 8 := by apply one_div_le_one_div_of_le (by norm_num); linarith
    nlinarith
  have hδ2' : δ ^ 2 ≤ 1 / (8 * k) := by
    calc δ ^ 2 ≤ 1 / (4 * ((t : ℝ) - 1)) := hδ2
      _ ≤ 1 / (8 * k) := by
          apply one_div_le_one_div_of_le (by positivity)
          linarith
  have hy0 : 1 / 4 - δ ^ 2 ≤ ξ * (1 - ξ) := by
    have h1 : 0 < δ - (ξ - 1 / 2) := by linarith
    have h2 : 0 < δ + (ξ - 1 / 2) := by linarith
    nlinarith [mul_pos h1 h2]
  have hδsmall : 4 * k * δ ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hδ2' (by positivity : (0 : ℝ) ≤ 4 * k)
    calc 4 * k * δ ^ 2 ≤ 4 * k * (1 / (8 * k)) := this
      _ = 1 / 2 := by field_simp; ring
  have hq0 : 0 ≤ 1 / 4 - δ ^ 2 := by
    have : δ ^ 2 ≤ 1 / 8 := by
      calc δ ^ 2 ≤ 1 / (8 * k) := hδ2'
        _ ≤ 1 / 8 := by apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  set x : ℝ := ((2 * k).choose k : ℝ) / 4 ^ k with hx
  have hx0 : 0 ≤ x := by positivity
  have hU := deriv_upper k _ _ hc0 hy00 hy1
  have hL := deriv_lower k _ _ δ hc0 hq0 hy0 hδsmall
  have hsU := sqrt_upper t k htk x hx0 (x_upper k)
  have hsL := sqrt_lower t k hk1 htk' x hx0 (x_lower k hk1)
  constructor
  · rw [hval]
    have := mul_le_mul_of_nonneg_right (hsL.trans hL) hδ0
    linarith
  · rw [hval]
    have := mul_le_mul_of_nonneg_right (hU.trans hsU) hδ0
    linarith

end L14Aux

open L14Aux in
theorem solution (t : ℕ) (ht : 4 ≤ t) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (2 * Real.sqrt ((t : ℝ) - 1))) :
    1 / 2 + (1 / 3) * Real.sqrt t * δ ≤ majorityWin t (1 / 2 + δ) ∧
      majorityWin t (1 / 2 + δ) ≤ 1 / 2 + Real.sqrt t * δ := by
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have hδ2 : δ ^ 2 ≤ 1 / (4 * ((t : ℝ) - 1)) := by
    have hs : 0 < Real.sqrt ((t : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have h1 : δ ^ 2 ≤ (1 / (2 * Real.sqrt ((t : ℝ) - 1))) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)] at h1
    norm_num at h1 ⊢
    linarith
  rcases Nat.even_or_odd' t with ⟨m, hm | hm⟩
  · -- t = 2m, m ≥ 2
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have htk : t = 2 * k + 2 := by omega
    subst htk
    rw [majorityWin_even]
    exact main_bounds (2 * k + 2) k (by omega) (by omega) le_rfl (Beven k) (Beven_half k)
      (deriv_Beven k) δ hδ0 hδ2
  · -- t = 2m + 1, m ≥ 2
    subst hm
    rw [majorityWin_odd]
    exact main_bounds (2 * m + 1) m (by omega) le_rfl (by omega) (Bodd m) (Bodd_half m)
      (deriv_Bodd m) δ hδ0 hδ2
