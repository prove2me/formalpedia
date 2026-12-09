-- Prove2me | solution 1 for TwoPathSNFCycleSquare.thm2_snf_coprimality_and_even_integrality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:29:50.800663+00:00
-- url     : https://prove2.me/submissions/4b95dfd0-0c1e-4a22-b086-c4642fb383be

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem solution :
    (∀ m : Nat, Nat.gcd (2 * m + 1) (m * (m + 1)) = 1) ∧
    (∀ m : Nat, (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1) ∧
    (∀ a b c d : Int, (a - b) % 2 = 0 → (c - d) % 2 = 0 → (a * c + b * d) % 2 = 0) ∧
    (∀ n i : Nat,
      let alt : Int := if i % 2 = 0 then 1 else -1
      let ui : Int := (if i == 0 then 1 else 0) + (if i == n - 1 then 1 else 0)
      let wi : Int := 2 * alt - (if i == 0 then 1 else 0) + (if i == n - 1 then 1 else 0)
      (ui - wi) % 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have hbez : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by
      have e1 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : (2 * m) * (2 * m) = 4 * (m * m) := by
          rw [Nat.mul_assoc 2 m (2 * m), Nat.mul_left_comm m 2 m, ← Nat.mul_assoc 2 2]
        omega
      have e2 : 4 * (m * (m + 1)) = 4 * (m * m) + 4 * m := by
        rw [Nat.mul_add m m 1, Nat.mul_one, Nat.mul_add 4 (m * m) m]
      omega
    let d := Nat.gcd (2 * m + 1) (m * (m + 1))
    have hd1 : d ∣ 2 * m + 1 := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ m * (m + 1) := Nat.gcd_dvd_right _ _
    have hd_sq : d ∣ (2 * m + 1) * (2 * m + 1) := Nat.dvd_trans hd1 (Nat.dvd_mul_right _ _)
    have hd_4 : d ∣ 4 * (m * (m + 1)) := Nat.dvd_trans hd2 (Nat.dvd_mul_left _ _)
    rw [hbez] at hd_sq
    have hd_one : d ∣ 1 := (Nat.dvd_add_right hd_4).mp hd_sq
    exact Nat.dvd_one.mp hd_one
  · intro m
    have e1 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : (2 * m) * (2 * m) = 4 * (m * m) := by
        rw [Nat.mul_assoc 2 m (2 * m), Nat.mul_left_comm m 2 m, ← Nat.mul_assoc 2 2]
      omega
    have e2 : 4 * (m * (m + 1)) = 4 * (m * m) + 4 * m := by
      rw [Nat.mul_add m m 1, Nat.mul_one, Nat.mul_add 4 (m * m) m]
    omega
  · intro a b c d hab hcd
    have h1 : a * c - b * d = (a - b) * c + b * (c - d) := by
      rw [Int.sub_mul, Int.mul_sub]
      omega
    have h2 : a * c + b * d = (a - b) * c + b * (c - d) + 2 * (b * d) := by omega
    rw [h2]
    have h3 : ((a - b) * c) % 2 = 0 := by rw [Int.mul_emod, hab]; omega
    have h4 : (b * (c - d)) % 2 = 0 := by rw [Int.mul_emod, hcd]; omega
    omega
  · intro n i
    dsimp only
    split <;> split <;> split <;> omega
