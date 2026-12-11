-- Prove2me | solution 2 for QuantumKExtendibility.amplitude_damping_threshold_and_composition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:35:07.458485+00:00
-- url     : https://prove2.me/submissions/240bd5d3-0b62-4a91-b125-9b71a9f5b374

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution
    (k G D : Int) (hk : 1 ≤ k) (hG : G ≤ D) :
    (k * (D - G) ≤ D ↔ (k - 1) * D ≤ k * G) ∧
    ((k - 1) * D ≤ k * G → 0 ≤ D - k * (D - G) ∧ D - k * (D - G) ≤ D) := by
  have hlin : k * (D - G) = k * D - k * G := Int.mul_sub k D G
  have hkm1 : (k - 1) * D = k * D - D := by rw [Int.sub_mul, Int.one_mul]
  have hnn : 0 ≤ k * (D - G) := Int.mul_nonneg (by omega) (by omega)
  constructor
  · omega
  · intro h
    omega
