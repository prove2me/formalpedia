-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T32_sos_detuning_certificate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:07:21.240143+00:00
-- url     : https://prove2.me/submissions/bb1fe2fa-296a-4d90-9ed0-9b8587651864

import Theorems.hex_03.hex_9e.Thm_QuantumEnzymeCatalysis_mul_sq_nonneg

open QuantumEnzymeCatalysis

theorem solution (A : Int) (hA : 0 ≤ A) :
    A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 ∧
    0 < A * (A * A) - 2 * (A * A) + A + 2 := by
  have heq : A * (A * A) - 2 * (A * A) + A + 2 = A * ((A - 1) * (A - 1)) + 2 := by
    have sq1 : (A - 1) * (A - 1) = A * A - 2 * A + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    rw [sq1]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
    have e2 : A * (2 * A) = 2 * (A * A) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
    rw [e2]
  refine ⟨heq, ?_⟩
  have hnn : 0 ≤ A * ((A - 1) * (A - 1)) := mul_sq_nonneg A (A - 1) hA
  omega
