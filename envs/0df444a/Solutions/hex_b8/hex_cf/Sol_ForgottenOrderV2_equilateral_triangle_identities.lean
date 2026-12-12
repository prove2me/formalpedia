-- Prove2me | solution 1 for ForgottenOrderV2.equilateral_triangle_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:32:28.226783+00:00
-- url     : https://prove2.me/submissions/ad3b35f7-02ea-4bd6-a4dc-db195ab1eb10

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (s3 : Int) (hs3 : s3 * s3 = 3) :
    (2 + (-1) + (-1) = 0) ∧
    (0 + (-s3) + s3 = 0) ∧
    (2 * 2 + 0 * 0 = 4) ∧
    ((-1) * (-1) + (-s3) * (-s3) = 4) ∧
    ((-1) * (-1) + s3 * s3 = 4) ∧
    ((2 * (-s3) - 0 * (-1)) * (2 * (-s3) - 0 * (-1)) = 12) := by
  have hsq : (-s3) * (-s3) = 3 := by
    have : (-s3) * (-s3) = s3 * s3 := by exact Int.neg_mul_neg s3 s3
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  have h1 : 2 * (-s3) - 0 * (-1) = -(2 * s3) := by omega
  rw [h1, Int.neg_mul_neg]
  have h2 : (2 * s3) * (2 * s3) = 4 * (s3 * s3) := by
    calc (2 * s3) * (2 * s3) = 2 * (s3 * (2 * s3)) := Int.mul_assoc 2 s3 (2 * s3)
      _ = 2 * ((s3 * 2) * s3) := by rw [Int.mul_assoc]
      _ = 2 * ((2 * s3) * s3) := by rw [Int.mul_comm s3 2]
      _ = 2 * (2 * (s3 * s3)) := by rw [Int.mul_assoc]
      _ = (2 * 2) * (s3 * s3) := by rw [← Int.mul_assoc]
  rw [h2, hs3]
  rfl
