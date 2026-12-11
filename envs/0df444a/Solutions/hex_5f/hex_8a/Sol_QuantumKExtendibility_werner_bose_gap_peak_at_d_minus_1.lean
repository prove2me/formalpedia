-- Prove2me | solution 1 for QuantumKExtendibility.werner_bose_gap_peak_at_d_minus_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:34:39.1713+00:00
-- url     : https://prove2.me/submissions/2a084345-9e4d-45ec-83e1-6b8e6318ff1f

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (d k : Nat) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    (d - 1) * (Nat.min k (d - 1) - 1) ≤ k * (d - 2) := by
  by_cases hle : k ≤ d - 1
  · have hmin : Nat.min k (d - 1) = k := Nat.min_eq_left hle
    rw [hmin]
    -- Need (d - 1) * (k - 1) <= k * (d - 2) <=> d*k - d - k + 1 <= d*k - 2*k <=> k + 1 <= d!
    have h1 : (d - 1) * (k - 1) + (d - 1) = (d - 1) * k := by
      have hk1 : k = (k - 1) + 1 := by omega
      calc (d - 1) * (k - 1) + (d - 1) = (d - 1) * ((k - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (d - 1) * k := by rw [← hk1]
    have h2 : k * (d - 2) + k = (d - 1) * k := by
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      calc k * (d - 2) + k = k * ((d - 2) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = k * (d - 1) := by rw [← hd1]
        _ = (d - 1) * k := Nat.mul_comm _ _
    omega
  · have hmin : Nat.min k (d - 1) = d - 1 := Nat.min_eq_right (by omega)
    rw [hmin]
    have hsub : d - 1 - 1 = d - 2 := by omega
    rw [hsub]
    exact Nat.mul_le_mul_right (d - 2) (by omega)
