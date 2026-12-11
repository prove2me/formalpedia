-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_strong_d34_sandwiches
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:24:12.872522+00:00
-- url     : https://prove2.me/submissions/61889b26-7712-4f3c-88ad-660551b7db1b

import Theorems.hex_a7.hex_34.Thm_HypercubeStarConesSNF_strong_d4_sandwich_core

open HypercubeStarConesSNF

theorem solution (d m : Nat) (hm : 2 ≤ m) :
    (3 ≤ d → (d + 1) * (d + 1) * m - (d + 2) * (d + 2) < 2 ^ d * (d * (m - 1) - 2)) ∧
    (4 ≤ d → 2 * ((d + 1) * (d + 1) * m - (d + 2) * (d + 2)) < 2 ^ d * (d * (m - 1) - 2)) := by
  constructor
  · intro hd
    if hd3 : d = 3 then
      subst hd3
      have h8 : 2 ^ 3 = 8 := rfl
      have h16 : (3 + 1) * (3 + 1) = 16 := rfl
      have h25 : (3 + 2) * (3 + 2) = 25 := rfl
      rw [h8, h16, h25]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      omega
    else
      have hd4 : 4 ≤ d := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd4
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hc := strong_d4_sandwich_core k r
      omega
  · intro hd4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd4
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact strong_d4_sandwich_core k r
