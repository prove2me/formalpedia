-- Prove2me | solution 1 for CollatzFrontier.syracuse_mod8_valuation_classification
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T17:48:02.847466+00:00
-- url     : https://prove2.me/submissions/b2454102-2399-41ff-a6a6-9946dbd8d461

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

lemma m8_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma m8_four_dvd {n : ℕ} (h : 2 ≤ (3 * n + 1).factorization 2) : 4 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma m8_eight_dvd {n : ℕ} (h : 3 ≤ (3 * n + 1).factorization 2) : 8 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma m8_mod_of_fact_ge_three {n : ℕ} (h : Odd n)
    (hv : 3 ≤ (3 * n + 1).factorization 2) : n % 8 = 5 := by
  have h8 := m8_eight_dvd hv
  have hmod : (3 * n + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  rcases h with ⟨k, hk⟩
  omega

lemma m8_fact_ge_three {n : ℕ} (hm : n % 8 = 5) :
    3 ≤ (3 * n + 1).factorization 2 := by
  have h8 : 8 ∣ 3 * n + 1 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h8)

lemma m8_fact_eq_two {n : ℕ} (hm : n % 8 = 1) :
    (3 * n + 1).factorization 2 = 2 := by
  have h4 : 4 ∣ 3 * n + 1 := by omega
  have hvge : 2 ≤ (3 * n + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h4)
  have hnot8 : ¬ 8 ∣ 3 * n + 1 := by
    intro h8
    have hmod : (3 * n + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    omega
  have hvle : (3 * n + 1).factorization 2 ≤ 2 := by
    by_contra hnot
    have hv3 : 3 ≤ (3 * n + 1).factorization 2 := by omega
    exact hnot8 (m8_eight_dvd hv3)
  omega

lemma m8_fact_eq_one {n : ℕ} (hm : n % 8 = 3 ∨ n % 8 = 7) :
    (3 * n + 1).factorization 2 = 1 := by
  have hodd : Odd n := by
    rcases hm with h | h
    · use (4 * (n / 8) + 1)
      omega
    · use (4 * (n / 8) + 3)
      omega
  have hvge := m8_fact_ge_one hodd
  have hnot4 : ¬ 4 ∣ 3 * n + 1 := by
    intro h4
    have hmod : (3 * n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    rcases hm with h | h <;> omega
  have hvle : (3 * n + 1).factorization 2 ≤ 1 := by
    by_contra hnot
    have hv2 : 2 ≤ (3 * n + 1).factorization 2 := by omega
    exact hnot4 (m8_four_dvd hv2)
  omega

lemma m8_fact_one_iff (n : ℕ) (hnodd : Odd n) :
    (3 * n + 1).factorization 2 = 1 ↔ (n % 8 = 3 ∨ n % 8 = 7) := by
  constructor
  · intro hv
    have hvge := m8_fact_ge_one hnodd
    have hnot4val : ¬ 2 ≤ (3 * n + 1).factorization 2 := by omega
    have hnot4 : ¬ 4 ∣ 3 * n + 1 := by
      intro h4
      have hv2 : 2 ≤ (3 * n + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h4)
      exact hnot4val hv2
    have hmod : (3 * n + 1) % 4 ≠ 0 := by
      intro hz
      exact hnot4 (Nat.dvd_of_mod_eq_zero hz)
    rcases hnodd with ⟨k, hk⟩
    omega
  · exact m8_fact_eq_one

lemma m8_fact_two_iff (n : ℕ) (hnodd : Odd n) :
    (3 * n + 1).factorization 2 = 2 ↔ n % 8 = 1 := by
  constructor
  · intro hv
    have h4 : 4 ∣ 3 * n + 1 := m8_four_dvd (by omega)
    have hnot8 : ¬ 8 ∣ 3 * n + 1 := by
      intro h8
      have hv3 : 3 ≤ (3 * n + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h8)
      omega
    have hmod4 : (3 * n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have hmod8 : (3 * n + 1) % 8 ≠ 0 := by
      intro hz
      exact hnot8 (Nat.dvd_of_mod_eq_zero hz)
    rcases hnodd with ⟨k, hk⟩
    omega
  · exact m8_fact_eq_two

lemma m8_pow_ge_eight {v : ℕ} (hv : 3 ≤ v) : 8 ≤ 2 ^ v := by
  simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv : 2 ^ 3 ≤ 2 ^ v)

theorem solution (n : ℕ) (hnodd : Odd n) :
    ((3 * n + 1).factorization 2 = 1 ↔ (n % 8 = 3 ∨ n % 8 = 7)) ∧
    ((3 * n + 1).factorization 2 = 2 ↔ n % 8 = 1) ∧
    (3 ≤ (3 * n + 1).factorization 2 ↔ n % 8 = 5) ∧
    ((n % 8 = 3 ∨ n % 8 = 7) → syracuseStep n = (3 * n + 1) / 2) ∧
    (n % 8 = 1 → syracuseStep n = (3 * n + 1) / 4) ∧
    (n % 8 = 5 → syracuseStep n ≤ (3 * n + 1) / 8) := by
  have h1 := m8_fact_one_iff n hnodd
  have h2 := m8_fact_two_iff n hnodd
  have h3i : 3 ≤ (3 * n + 1).factorization 2 → n % 8 = 5 := m8_mod_of_fact_ge_three hnodd
  have h3s : n % 8 = 5 → 3 ≤ (3 * n + 1).factorization 2 := m8_fact_ge_three
  constructor
  · exact h1
  constructor
  · exact h2
  constructor
  · exact ⟨h3i, h3s⟩
  constructor
  · intro hm
    have hv := (m8_fact_eq_one hm)
    change (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2 = (3 * n + 1) / 2
    rw [hv]
    norm_num
  constructor
  · intro hm
    have hv := m8_fact_eq_two hm
    change (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2 = (3 * n + 1) / 4
    rw [hv]
    norm_num
  · intro hm
    have hv := m8_fact_ge_three hm
    have hpow := m8_pow_ge_eight hv
    change (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2 ≤ (3 * n + 1) / 8
    exact Nat.div_le_div_left hpow (by norm_num : 0 < 8)
