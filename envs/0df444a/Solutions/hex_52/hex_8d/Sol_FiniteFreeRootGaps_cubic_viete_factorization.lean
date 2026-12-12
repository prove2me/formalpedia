-- Prove2me | solution 1 for FiniteFreeRootGaps.cubic_viete_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:14:18.079515+00:00
-- url     : https://prove2.me/submissions/47694b35-108b-4b54-a34c-82e2c64fcf01

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (p q : Int) :
    let P := p * p
    let Q := q * q
    Q * Q * Q - P * ((3 * Q - 4 * P) * (3 * Q - 4 * P)) =
    (Q - P) * ((Q - 4 * P) * (Q - 4 * P)) := by
  simp only
  let P := p * p
  let Q := q * q
  change Q * Q * Q - P * ((3 * Q - 4 * P) * (3 * Q - 4 * P)) =
         (Q - P) * ((Q - 4 * P) * (Q - 4 * P))
  have hl : (3 * Q - 4 * P) * (3 * Q - 4 * P) =
            9 * (Q * Q) - 24 * (P * Q) + 16 * (P * P) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 3 * Q * (3 * Q) = 9 * (Q * Q) := by
      have : 3 * Q * (3 * Q) = (3 * 3) * (Q * Q) := by ac_rfl
      rw [this]; omega
    have e2 : 3 * Q * (4 * P) = 12 * (P * Q) := by
      have : 3 * Q * (4 * P) = (3 * 4) * (P * Q) := by ac_rfl
      rw [this]; omega
    have e3 : 4 * P * (3 * Q) = 12 * (P * Q) := by
      have : 4 * P * (3 * Q) = (4 * 3) * (P * Q) := by ac_rfl
      rw [this]; omega
    have e4 : 4 * P * (4 * P) = 16 * (P * P) := by
      have : 4 * P * (4 * P) = (4 * 4) * (P * P) := by ac_rfl
      rw [this]; omega
    rw [e1, e2, e3, e4]; omega
  have hr : (Q - 4 * P) * (Q - 4 * P) =
            Q * Q - 8 * (P * Q) + 16 * (P * P) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e2 : Q * (4 * P) = 4 * (P * Q) := by ac_rfl
    have e3 : 4 * P * Q = 4 * (P * Q) := by ac_rfl
    have e4 : 4 * P * (4 * P) = 16 * (P * P) := by
      have : 4 * P * (4 * P) = (4 * 4) * (P * P) := by ac_rfl
      rw [this]; omega
    rw [e2, e3, e4]; omega
  rw [hl, hr]
  rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
  have k1 : P * (9 * (Q * Q)) = 9 * (P * Q * Q) := by ac_rfl
  have k2 : P * (24 * (P * Q)) = 24 * (P * P * Q) := by ac_rfl
  have k3 : P * (16 * (P * P)) = 16 * (P * P * P) := by ac_rfl
  have k4 : Q * (Q * Q) = Q * Q * Q := by ac_rfl
  have k5 : Q * (8 * (P * Q)) = 8 * (P * Q * Q) := by ac_rfl
  have k6 : Q * (16 * (P * P)) = 16 * (P * P * Q) := by ac_rfl
  have k7 : P * (Q * Q) = P * Q * Q := by ac_rfl
  have k8 : P * (8 * (P * Q)) = 8 * (P * P * Q) := by ac_rfl
  rw [k1, k2, k3, k4, k5, k6, k7, k8]
  omega
