-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_small_Mtot_K_ge16
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:40:31.441725+00:00
-- url     : https://prove2.me/submissions/2e8b64a5-9417-4692-9329-4005656b458a

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution (K Mtot m dm : Nat)
    (hK : 16 ≤ K) (hM_le : Mtot ≤ 5) (hm : 2 ≤ m)
    (hsum : m * dm ≤ Mtot) :
    (m ≤ 3 ∧ 3 * m ≤ K - Mtot) ∨
    (m = 4 ∧ dm ≤ Mtot - (3 * 4 - (K - Mtot))) ∨
    (5 ≤ m ∧ dm ≤ Mtot - 3) ∨
    dm = 0 := by
  by_cases hdm : dm = 0
  · exact Or.inr (Or.inr (Or.inr hdm))
  · by_cases hm3 : m ≤ 3
    · exact Or.inl ⟨hm3, by omega⟩
    · by_cases hm4 : m = 4
      · rw [hm4] at hsum
        exact Or.inr (Or.inl ⟨hm4, by omega⟩)
      · have h5 : 5 ≤ m := by omega
        have hdm1 : dm = 1 := by
          have hge : 5 * dm ≤ m * dm := Nat.mul_le_mul_right dm h5
          omega
        have hM5 : Mtot = 5 := by
          have hge : 5 * 1 ≤ m * dm := by
            rw [hdm1]
            omega
          omega
        exact Or.inr (Or.inr (Or.inl ⟨h5, by omega⟩))
