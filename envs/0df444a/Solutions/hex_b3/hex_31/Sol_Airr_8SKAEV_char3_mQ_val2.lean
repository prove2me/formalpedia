-- Prove2me | solution 1 for Airr_8SKAEV.char3_mQ_val2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:51:35.44435+00:00
-- url     : https://prove2.me/submissions/8a76fd9a-f77e-43fa-a5dd-2eb9ccf1aa19

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV
import Theorems.hex_4c.hex_02.Thm_Airr_8SKAEV_pow3_even_dvd_81
import Theorems.hex_3a.hex_7f.Thm_Airr_8SKAEV_pow3_even_ge_81
import Theorems.hex_e5.hex_99.Thm_Airr_8SKAEV_pow3_even_mod4

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 2) :
    let q := 3 ^ (2 * s)
    4 ∣ (9 * q * q - 37 * q + 36) ∧
    9 ∣ ((9 * q * q - 37 * q + 36) / 4) ∧
    ¬ (27 ∣ ((9 * q * q - 37 * q + 36) / 4)) := by
  intro q
  have hq : q ≥ 81 := pow3_even_ge_81 s hs
  have h81 : 81 ∣ q := pow3_even_dvd_81 s hs
  have hm4 : q % 4 = 1 := pow3_even_mod4 s
  have h37q_le : 37 * q ≤ 9 * q * q := by
    have : 37 ≤ 9 * q := by omega
    exact Nat.mul_le_mul_right q this
  have h4 : 4 ∣ (9 * q * q - 37 * q + 36) := by
    have hm4_sq : (9 * q * q) % 4 = 1 := by
      have hqq : (q * q) % 4 = 1 := by
        calc (q * q) % 4 = ((q % 4) * (q % 4)) % 4 := Nat.mul_mod q q 4
          _ = 1 := by rw [hm4]
      calc (9 * q * q) % 4 = (9 * (q * q)) % 4 := by rw [Nat.mul_assoc]
        _ = ((9 % 4) * ((q * q) % 4)) % 4 := Nat.mul_mod 9 (q * q) 4
        _ = 1 := by rw [hqq]
    have hm4_37 : (37 * q) % 4 = 1 := by
      calc (37 * q) % 4 = ((37 % 4) * (q % 4)) % 4 := Nat.mul_mod 37 q 4
        _ = 1 := by rw [hm4]
    omega
  rcases h81 with ⟨k, hk⟩
  have h9div : 9 ∣ ((9 * q * q - 37 * q + 36) / 4) := by
    have h27k : 27 ∣ 9 * q * q := by
      have h9q : 9 * q * q = 27 * (27 * k * q) := by
        rw [hk, ← Nat.mul_assoc 9 81 k]
        have h729 : 9 * 81 = 27 * 27 := by decide
        rw [h729, Nat.mul_assoc 27 27 k, Nat.mul_assoc 27 (27 * k) (81 * k)]
      exact ⟨27 * k * q, h9q⟩
    have h9q37 : 9 ∣ 37 * q := by
      have h81_9 : 37 * 81 = 9 * (9 * 37) := by decide
      refine ⟨9 * (37 * k), ?_⟩
      rw [hk, ← Nat.mul_assoc 37 81 k, h81_9, Nat.mul_assoc 9 (9 * 37) k, Nat.mul_assoc 9 37 k]
    have h9sq : 9 ∣ 9 * q * q := Nat.dvd_trans (by decide : 9 ∣ 27) h27k
    have h36 : 36 ∣ (9 * q * q - 37 * q + 36) := by
      have h9n : 9 ∣ (9 * q * q - 37 * q + 36) := by
        have hdiff : 9 ∣ (9 * q * q - 37 * q) := Nat.dvd_sub h9sq h9q37
        exact Nat.dvd_add hdiff (by decide : 9 ∣ 36)
      rcases h9n with ⟨b, hb⟩
      rcases h4 with ⟨a, ha⟩
      exact ⟨a - 2 * b, by omega⟩
    rcases h36 with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hn27 : ¬ (27 ∣ ((9 * q * q - 37 * q + 36) / 4)) := by
    intro h
    rcases h with ⟨m, hm⟩
    have h27 : 27 ∣ (9 * q * q - 37 * q + 36) := ⟨4 * m, by omega⟩
    have h27q : 27 ∣ q := ⟨3 * k, by rw [hk]; omega⟩
    have h27sq : 27 ∣ 9 * q * q := by
      rw [Nat.mul_assoc]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h27q q) 9
    have h27lin : 27 ∣ 37 * q := Nat.dvd_mul_left_of_dvd h27q 37
    have h27diff : 27 ∣ (9 * q * q - 37 * q) := Nat.dvd_sub h27sq h27lin
    have h36 : 27 ∣ 36 := (Nat.dvd_add_right h27diff).mp h27
    omega
  exact ⟨h4, h9div, hn27⟩
