-- Prove2me | solution 1 for NonPerronKyFan.sqrt5_irrational_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:36:11.447996+00:00
-- url     : https://prove2.me/submissions/af1a619f-c6b3-46ca-a3d2-80502341ddb9

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4
import Theorems.hex_86.hex_0f.Thm_NonPerronKyFan_five_dvd_of_five_dvd_sq

open NonPerronKyFan

theorem solution : ∀ a b : Nat, a * a = 5 * (b * b) → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b * b = 0 := by omega
      have hb : b = 0 := by
        rcases Nat.eq_zero_or_pos b with h | h
        · exact h
        · have : 0 < b * b := Nat.mul_pos h h
          omega
      exact ⟨rfl, hb⟩
    · have ha5 : 5 ∣ a := five_dvd_of_five_dvd_sq a ⟨b * b, hab⟩
      rcases ha5 with ⟨a', ha'⟩
      have hb5sq : b * b = 5 * (a' * a') := by
        have h1 : (5 * a') * (5 * a') = 5 * (5 * (a' * a')) := by
          rw [Nat.mul_assoc 5 a' (5 * a'), ← Nat.mul_assoc a' 5 a', Nat.mul_comm a' 5,
              Nat.mul_assoc 5 a' a']
        rw [ha', h1] at hab
        omega
      have hb5 : 5 ∣ b := five_dvd_of_five_dvd_sq b ⟨a' * a', hb5sq⟩
      rcases hb5 with ⟨b', hb'⟩
      have hsub : a' * a' = 5 * (b' * b') := by
        have h2 : (5 * b') * (5 * b') = 5 * (5 * (b' * b')) := by
          rw [Nat.mul_assoc 5 b' (5 * b'), ← Nat.mul_assoc b' 5 b', Nat.mul_comm b' 5,
              Nat.mul_assoc 5 b' b']
        rw [hb', h2] at hb5sq
        omega
      have hlt : a' < a := by omega
      have hrec := ih a' hlt b' hsub
      omega
