-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_twentynine_b_one_D87_q4_31_absurd_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-18T06:40:44.163892+00:00
-- url     : https://prove2.me/submissions/2f74daca-cd59-4e90-9eab-75a17872efef

-- b=1 weak-floor D87 terminal (clone of accepted D45 weak proof)
import Mathlib
import Theorems.hex_31.hex_99.Thm_OddPerfectNumber_geom_ratio_lower_three_ge_six
import Theorems.hex_63.hex_69.Thm_OddPerfectNumber_geom_ratio_lower_thirtyone_ge_two
import Theorems.hex_ae.hex_46.Thm_OddPerfectNumber_geom_sum_last_three_terms_le

open OddPerfectNumber

theorem solution (m a b c e D p q4 sigma : Nat)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 29 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma =
      (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 29 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hrel : D * sigma = p * m ^ 2)
    (hD : D = 87) (hp_eq : p = 2 * D - 1) (hq4 : q4 = 31)
    (hb1 : b = 1) (ha : 3 ≤ a) (hc : 2 ≤ c) (he : 1 ≤ e) :
    False := by
  subst hq4
  have h6 : 6 ≤ 2 * a := by omega
  have h2 : 2 ≤ 2 * e := by omega
  have hn29 : 2 ≤ 2 * c := by omega
  have hb2 : 2 * b + 1 = 3 := by omega
  have hS5eq : (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) = 31 := by
    rw [hb2]; decide
  have h52b : 5 ^ (2*b) = 25 := by
    have : 2 * b = 2 := by omega
    rw [this]; norm_num
  have h3 := geom_ratio_lower_three_ge_six (2 * a) (by omega)
  have h31 := geom_ratio_lower_thirtyone_ge_two (2 * e) h2
  have hlast29 := geom_sum_last_three_terms_le 29 (2 * c) hn29
  have hpow1 : 29 ^ (2*c) = (29*29) * 29^(2*c-2) := by
    calc
      29 ^ (2*c) = 29 ^ ((2*c-2) + 2) := by congr 1 <;> omega
      _ = (29*29) * 29^(2*c-2) := by rw [pow_add]; ring
  have hpow2 : 29 ^ (2*c-1) = 29 * 29^(2*c-2) := by
    calc
      29 ^ (2*c-1) = 29 ^ ((2*c-2) + 1) := by congr 1 <;> omega
      _ = 29 * 29^(2*c-2) := by rw [pow_add]; ring
  have heq : ((29*29) + 29 + 1) * 29 ^ (2*c)
      = (29*29) * ((29*29) * 29^(2*c-2) + 29 * 29^(2*c-2) + 29^(2*c-2)) := by
    rw [hpow1]; ring
  have hlin :
      ((29*29) + 29 + 1) * 29 ^ (2*c) ≤
        (29*29) * (29 ^ (2*c) + 29 ^ (2*c-1) + 29 ^ (2*c-2)) := by
    rw [heq, ← hpow1, ← hpow2]
  have hscaled := Nat.mul_le_mul_left (29*29) hlast29
  have h29t :
      ((29*29) + 29 + 1) * 29 ^ (2*c) ≤
        (29*29) * (∑ i ∈ Finset.range (2*c + 1), 29 ^ i) := by
    calc
      ((29*29) + 29 + 1) * 29 ^ (2*c) ≤
          (29*29) * (29 ^ (2*c) + 29 ^ (2*c-1) + 29 ^ (2*c-2)) := hlin
      _ ≤ (29*29) * (∑ i ∈ Finset.range (2*c + 1), 29 ^ i) :=
        hscaled
  have e1 := Nat.mul_le_mul h3 h31
  have e2 := Nat.mul_le_mul e1 h29t
  have e3 := Nat.mul_le_mul e2 (le_refl 31)
  have e3b : 87 * (((1093 * 3 ^ (2*a)) * (993 * 31 ^ (2*e))) *
        ((((29*29) + 29 + 1) * 29 ^ (2*c))) * 31)
      ≤ 87 * (((729 * ∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
        (961 * ∑ i ∈ Finset.range (2*e + 1), 31 ^ i)) *
        (((29*29) * ∑ i ∈ Finset.range (2*c + 1), 29 ^ i)) * 31) :=
    Nat.mul_le_mul (le_refl 87) e3
  have r1 : 87 * (((1093 * 3 ^ (2*a)) * (993 * 31 ^ (2*e))) *
        ((((29*29) + 29 + 1) * 29 ^ (2*c))) * 31)
      = 2549579226363 * (3 ^ (2*a) * 31 ^ (2*e) * 29 ^ (2*c)) := by
    ring
  have r2 : 87 * (((729 * ∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
        (961 * ∑ i ∈ Finset.range (2*e + 1), 31 ^ i)) *
        (((29*29) * ∑ i ∈ Finset.range (2*c + 1), 29 ^ i)) * 31)
      = 51258532023 * sigma := by
    rw [hsigma, hS5eq]; ring
  have hLow : 2549579226363 * (3 ^ (2*a) * 31 ^ (2*e) * 29 ^ (2*c))
      ≤ 51258532023 * sigma := by
    rw [← r1, ← r2]; exact e3b
  have hp173 : p = 173 := by omega
  have hrel87 : 87 * sigma = 173 * m ^ 2 := by
    rw [← hD, ← hp173]; exact hrel
  have hm2 : m ^ 2 = 25 * (3 ^ (2*a) * 31 ^ (2*e) * 29 ^ (2*c)) := by
    rw [hfac, h52b]; ring
  have hU : 51258532023 * sigma
      = 2548197137925 * (3 ^ (2*a) * 31 ^ (2*e) * 29 ^ (2*c)) := by
    have hM : 51258532023 * sigma = 589178529 * (87 * sigma) := by ring
    rw [hM, hrel87, hm2]; ring
  have hXpos : 0 < 3 ^ (2*a) * 31 ^ (2*e) * 29 ^ (2*c) := by
    positivity
  have hle : 2549579226363 * (3 ^ (2*a) * 31 ^ (2*e) * 29 ^ (2*c))
      ≤ 2548197137925 * (3 ^ (2*a) * 31 ^ (2*e) * 29 ^ (2*c)) := by
    rw [← hU]; exact hLow
  have hLU : 2549579226363 ≤ 2548197137925 :=
    le_of_mul_le_mul_right hle hXpos
  norm_num at hLU
