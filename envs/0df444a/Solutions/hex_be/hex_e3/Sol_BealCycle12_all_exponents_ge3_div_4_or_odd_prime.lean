-- Prove2me | solution 1 for BealCycle12.all_exponents_ge3_div_4_or_odd_prime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:46:58.198387+00:00
-- url     : https://prove2.me/submissions/0388419d-d04d-4de7-98b9-992149e7de51

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE
import Theorems.hex_2f.hex_a5.Thm_BealCycle12_odd_ge3_has_odd_prime_factor

open BealCycle12

theorem solution (n : Nat) (hn : n >= 3) :
    (4 ∣ n) ∨ (∃ p : Nat, p >= 3 ∧ p % 2 = 1 ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬(d ∣ p)) := by
  if h4 : 4 ∣ n then
    exact Or.inl h4
  else
    right
    if h2 : n % 2 = 1 then
      rcases odd_ge3_has_odd_prime_factor n hn h2 with ⟨p, hp3, hpodd, hpdvd, hpmin⟩
      refine ⟨p, hp3, hpodd, hpdvd, ?_⟩
      intro d hd1 hd2 hdp
      exact hpmin d hd1 hd2 (Nat.dvd_trans hdp hpdvd)
    else
      have hhalf_ge3 : n / 2 ≥ 3 := by omega
      have hhalf_odd : (n / 2) % 2 = 1 := by
        have hmod4 : n % 4 ≠ 0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
        omega
      rcases odd_ge3_has_odd_prime_factor (n / 2) hhalf_ge3 hhalf_odd with ⟨p, hp3, hpodd, hpdvd, hpmin⟩
      have hpdvd_n : p ∣ n := by
        rcases hpdvd with ⟨q, hq⟩
        refine ⟨2 * q, ?_⟩
        have h2eq : n = 2 * (n / 2) := by omega
        calc
          n = 2 * (n / 2) := h2eq
          _ = 2 * (p * q) := by rw [hq]
          _ = p * (2 * q) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
      refine ⟨p, hp3, hpodd, hpdvd_n, ?_⟩
      intro d hd1 hd2 hdp
      exact hpmin d hd1 hd2 (Nat.dvd_trans hdp hpdvd)
