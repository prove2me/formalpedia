-- Prove2me | solution 2 for NDLEnergy.symplectic_srg_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:04:29.876381+00:00
-- url     : https://prove2.me/submissions/fcc6c314-bb3b-4b71-bfcf-aa597c76d8f7

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (q Q : Int) :
    q * (Q * Q) - (q - 1) * (Q * Q) = Q * Q ∧
      (q - 1) * (q * (Q * Q)) * (Q * Q - 1) =
        ((q - 1) * (Q * Q)) * (q * q * (Q * Q) - 1 - (q - 1) * (q * (Q * Q) + 1)) := by
  constructor
  · rw [Int.sub_mul, Int.one_mul]; omega
  · have hinner : q * q * (Q * Q) - 1 - (q - 1) * (q * (Q * Q) + 1) = q * (Q * Q - 1) := by
      have e1 : (q - 1) * (q * (Q * Q) + 1) = q * q * (Q * Q) + q - q * (Q * Q) - 1 := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one, ← Int.mul_assoc]
        omega
      rw [e1, Int.mul_sub, Int.mul_one]
      omega
    rw [hinner]
    have lhs_rw : (q - 1) * (q * (Q * Q)) * (Q * Q - 1) = (q - 1) * (Q * Q) * (q * (Q * Q - 1)) := by
      rw [Int.mul_comm q (Q * Q), ← Int.mul_assoc (q - 1) (Q * Q) q]
      rw [Int.mul_assoc ((q - 1) * (Q * Q)) q (Q * Q - 1)]
    exact lhs_rw
