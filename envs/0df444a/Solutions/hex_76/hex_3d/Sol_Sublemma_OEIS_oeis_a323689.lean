-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a323689
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:52.674112+00:00
-- url     : https://prove2.me/submissions/7d0dc8f7-e315-47de-8ce5-807169b74f84

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Sublemma_Rem_oeis_a323689

set_option autoImplicit false

open Problem
open PowerSeries

namespace A323689P

open PowerSeries Problem

noncomputable def G {R : Type*} [CommRing R] (j : R) (d : ℕ) : PowerSeries R :=
  mk fun k => if d ∣ k then j ^ (k / d) else 0

lemma one_add_mul_G {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (j : R) (d : ℕ) (hd : 0 < d) :
    (1 + C j * X ^ d) * G j d = 1 := by
  ext k
  simp only [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul', G, coeff_mk, coeff_one]
  by_cases hdk : d ∣ k
  · obtain ⟨_ | c, rfl⟩ := hdk
    · simp; omega
    · simp [Nat.mul_succ, hd, Nat.mul_div_cancel_left _ hd, hd.ne']
      rw [← pow_succ', ← two_mul, h2, zero_mul]
  · have : k ≠ 0 := by rintro rfl; simp at hdk
    by_cases hle : d ≤ k <;> simp [*]
    rintro h; cases le_antisymm h hle; simp at hdk

abbrev Q := GaussianInt ⧸ Ideal.span {(2 : GaussianInt)}
noncomputable abbrev pr : GaussianInt →+* Q := Ideal.Quotient.mk _

lemma two_eq_zero : (2 : Q) = 0 :=
  (map_ofNat pr 2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))

lemma gi_mul_gi : gi * gi = -1 := by decide

lemma map_summand (n : ℕ) (hn : 0 < n) :
    map pr (summand n) = C (pr gi) ^ n * G (pr gi) n := by
  have hu : IsUnit ((1 + C gi * X ^ n : PowerSeries GaussianInt) ^ (n + 1)) :=
    .pow _ (isUnit_iff_constantCoeff.2 (by simp [hn.ne']))
  have hv := congrArg (map pr) (Ring.mul_inverse_cancel _ hu)
  have hj : pr gi * pr gi = 1 := by
    rw [← map_mul, gi_mul_gi, map_neg, map_one]; linear_combination -two_eq_zero
  simp only [map_mul, map_pow, map_add, map_one, map_C, map_X] at hv
  simp only [summand, map_mul, map_pow, map_add, map_X, map_C]
  generalize map pr (Ring.inverse _) = v at hv ⊢
  rw [show X ^ n + C (pr gi) = C (pr gi) * (1 + C (pr gi) * X ^ n) by
    linear_combination (-X ^ n) * (by rw [← map_mul, hj, map_one] : C (pr gi) * C (pr gi) = 1), mul_pow]
  linear_combination (-(C (pr gi) ^ n * (1 + C (pr gi) * X ^ n) ^ n * v)) *
    one_add_mul_G two_eq_zero (pr gi) n hn + C (pr gi) ^ n * G (pr gi) n * hv

lemma coeff_map_sum (m : ℕ) :
    pr (coeff m (∑ n ∈ Finset.Icc 1 m, summand n)) =
      pr (∑ n ∈ Finset.Icc 1 m, if n ∣ m then gi ^ (n + m / n) else 0) := by
  rw [← coeff_map, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_summand n (Finset.mem_Icc.1 hn).1, ← map_pow, coeff_C_mul, G, coeff_mk, apply_ite pr]
  split_ifs <;> simp [pow_add]

def reMod2 : GaussianInt →+ ZMod 2 where
  toFun z := ((z.re : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' z w := by simp

lemma re_gi_pow : ∀ k : ℕ, reMod2 (gi ^ k) = if Even k then 1 else 0
  | 0 => by simp [reMod2]
  | 1 => by simp [reMod2, gi]
  | k + 2 => by
    rw [pow_add, sq, gi_mul_gi, mul_neg_one, map_neg, re_gi_pow k, ZMod.neg_eq_self_mod_two]
    simp [Nat.even_add]

lemma a_mod_two (m : ℕ) (hm : 1 ≤ m) :
    ((a m : ℤ) : ZMod 2) = ∑ p ∈ m.divisorsAntidiagonal, if p.1 = p.2 then 1 else 0 := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (coeff_map_sum m))
  have hre : reMod2 (coeff m (∑ n ∈ Finset.Icc 1 m, summand n)) = reMod2 (∑ n ∈ Finset.Icc 1 m,
      if n ∣ m then gi ^ (n + m / n) else 0) :=
    sub_eq_zero.1 (by rw [← map_sub, ← ht]; simp [reMod2, Zsqrtd.re_mul]; exact .inr rfl)
  simp only [a, if_neg (by omega : m ≠ 0)]
  change reMod2 _ = _
  rw [hre, map_sum]
  simp only [apply_ite reMod2, map_zero, re_gi_pow]
  rw [← Finset.sum_filter, show {n ∈ Finset.Icc 1 m | n ∣ m} = m.divisors by
      ext; simp; exact ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm, Nat.le_of_dvd hm h.1⟩, h.1⟩⟩,
    ← Nat.sum_divisorsAntidiagonal (fun i j => if Even (i + j) then (1 : ZMod 2) else 0),
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun ⟨i, j⟩ _ h e => h ?_)
    (fun p => Nat.swap_mem_divisorsAntidiagonal.2) fun p _ => p.swap_swap
  · simp [add_comm, eq_comm, CharTwo.add_self_eq_zero]
  · simp [Prod.ext_iff] at e; simp [e.1]
end A323689P

open A323689P Problem in
theorem solution : ∀ m : ℕ, 1 ≤ m → (Odd (a m) ↔ ∃ k : ℕ, m = k ^ 2) := by
  intro m hm
  rw [← ZMod.intCast_eq_one_iff_odd, a_mod_two m hm]
  by_cases h : ∃ k : ℕ, m = k ^ 2
  · obtain ⟨k, rfl⟩ := h
    refine iff_of_true ?_ ⟨k, rfl⟩
    rw [Finset.sum_congr rfl (g := fun p => if p = (k, k) then 1 else 0), Finset.sum_ite_eq']
    · simp [sq]; rintro rfl; simp at hm
    · rintro ⟨i, j⟩ hp
      simp only [Nat.mem_divisorsAntidiagonal] at hp
      split_ifs <;> simp_all [Prod.ext_iff, sq, Nat.mul_self_inj]
  · refine iff_of_false ?_ h
    rw [Finset.sum_eq_zero]
    · decide
    · rintro ⟨i, j⟩ hp
      simp only [Nat.mem_divisorsAntidiagonal] at hp
      exact if_neg fun e : i = j => h ⟨i, by rw [sq, ← hp.1, e]⟩
