-- Prove2me | solution 1 for QuantumKExtendibility.td_phase2_sign_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:34:05.53969+00:00
-- url     : https://prove2.me/submissions/ba63747f-c548-4891-8126-2ba960f7c72f

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (k R D : Int) (hk : 2 ≤ k) (hD : 0 < D)
    (hlo : D < 2 * k * R) (hhi : 2 * k * R < (2 * k + 1) * D) :
    (2 * k * R - D) * (2 * k * R - (2 * k + 1) * D) < 0 ∧
    (2 * k * R) * (2 * k * R - (2 * k + 2) * D) - (2 * k - 1) * (D * D) < 0 := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < 2 * k * R - D := by omega
    have hneg : 2 * k * R - (2 * k + 1) * D < 0 := by omega
    have : 0 < (2 * k * R - D) * ((2 * k + 1) * D - 2 * k * R) := Int.mul_pos hpos (by omega)
    have hflip : (2 * k * R - D) * (2 * k * R - (2 * k + 1) * D) =
        -((2 * k * R - D) * ((2 * k + 1) * D - 2 * k * R)) := by
      rw [Int.mul_sub, Int.mul_sub]; omega
    omega
  · have hpos1 : 0 < 2 * k * R := by omega
    have hlt2 : 2 * k * R < (2 * k + 2) * D := by
      have : (2 * k + 1) * D < (2 * k + 2) * D := by
        rw [Int.add_mul, Int.add_mul, Int.one_mul]
        have : 2 * D = D + D := Int.two_mul D
        omega
      omega
    have hprod_neg : (2 * k * R) * (2 * k * R - (2 * k + 2) * D) < 0 := by
      have : 0 < (2 * k * R) * ((2 * k + 2) * D - 2 * k * R) := Int.mul_pos hpos1 (by omega)
      have hflip : (2 * k * R) * (2 * k * R - (2 * k + 2) * D) =
          -((2 * k * R) * ((2 * k + 2) * D - 2 * k * R)) := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      omega
    have hterm_pos : 0 < (2 * k - 1) * (D * D) := Int.mul_pos (by omega) (Int.mul_pos hD hD)
    omega
