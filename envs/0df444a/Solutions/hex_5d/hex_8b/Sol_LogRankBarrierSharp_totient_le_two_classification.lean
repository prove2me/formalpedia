-- Prove2me | solution 1 for LogRankBarrierSharp.totient_le_two_classification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:53:46.016042+00:00
-- url     : https://prove2.me/submissions/1e1e404b-71e7-4532-ad60-0637cc8fdbf9

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_ce.hex_c2.Thm_LogRankBarrierSharp_gcd_eq_one_of_odd_linear

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (n : Nat) (hn : 1 ≤ n)
    (hnot : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 6) :
    ∃ a₁ a₂ a₃ a₄ : Nat,
      1 ≤ a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < n ∧
      Nat.gcd a₁ n = 1 ∧ Nat.gcd a₂ n = 1 ∧ Nat.gcd a₃ n = 1 ∧ Nat.gcd a₄ n = 1 := by
  by_cases h5 : n = 5
  · subst h5; exact ⟨1, 2, 3, 4, by decide⟩
  · have hge7 : 7 ≤ n := by omega
    have hgcd_nm1 : Nat.gcd (n - 1) n = 1 := by
      have hd1 : Nat.gcd (n - 1) n ∣ n - 1 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (n - 1) n ∣ n := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd (n - 1) n ∣ n - (n - 1) := Nat.dvd_sub hd2 hd1
      have h1 : n - (n - 1) = 1 := by omega
      rw [h1] at hd3
      exact Nat.eq_one_of_dvd_one hd3
    by_cases hodd : n % 2 = 1
    · refine ⟨1, 2, n - 2, n - 1, by omega, by omega, by omega, by omega, by omega,
        Nat.gcd_one_left n, ?_, ?_, hgcd_nm1⟩
      · have hd1 : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd 2 n ∣ n := Nat.gcd_dvd_right _ _
        have hle2 : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by omega) hd1
        have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left n (by omega)
        by_cases h2 : Nat.gcd 2 n = 2
        · rw [h2] at hd2; rcases hd2 with ⟨k, hk⟩; omega
        · omega
      · have hd1 : Nat.gcd (n - 2) n ∣ n - 2 := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd (n - 2) n ∣ n := Nat.gcd_dvd_right _ _
        have hd3 : Nat.gcd (n - 2) n ∣ n - (n - 2) := Nat.dvd_sub hd2 hd1
        have h2eq : n - (n - 2) = 2 := by omega
        rw [h2eq] at hd3
        have hle2 : Nat.gcd (n - 2) n ≤ 2 := Nat.le_of_dvd (by omega) hd3
        have hpos : 0 < Nat.gcd (n - 2) n := Nat.gcd_pos_of_pos_left n (by omega)
        by_cases h2 : Nat.gcd (n - 2) n = 2
        · rw [h2] at hd2; rcases hd2 with ⟨k, hk⟩; omega
        · omega
    · by_cases hmod4 : n % 4 = 0
      · let k := n / 4
        have hk : 2 ≤ k := by dsimp [k]; omega
        have hn4k : n = 4 * k := by dsimp [k]; omega
        refine ⟨1, 2 * k - 1, 2 * k + 1, 4 * k - 1,
          by omega, by omega, by omega, by omega, by omega,
          Nat.gcd_one_left n,
          gcd_eq_one_of_odd_linear (2 * k - 1) n 2 (by omega) (Or.inl (by omega)) (Or.inl rfl),
          gcd_eq_one_of_odd_linear (2 * k + 1) n 2 (by omega) (Or.inr (by omega)) (Or.inl rfl),
          by rw [← hn4k]; exact hgcd_nm1⟩
      · let k := (n - 2) / 4
        have hk : 2 ≤ k := by dsimp [k]; omega
        have hn4k2 : n = 4 * k + 2 := by dsimp [k]; omega
        refine ⟨1, 2 * k - 1, 2 * k + 3, 4 * k + 1,
          by omega, by omega, by omega, by omega, by omega,
          Nat.gcd_one_left n,
          gcd_eq_one_of_odd_linear (2 * k - 1) n 4 (by omega) (Or.inl (by omega)) (Or.inr rfl),
          gcd_eq_one_of_odd_linear (2 * k + 3) n 4 (by omega) (Or.inr (by omega)) (Or.inr rfl),
          by have hnm : 4 * k + 1 = n - 1 := by omega
             rw [hnm]; exact hgcd_nm1⟩
