-- Prove2me | solution 1 for QuantumMolecularMotors.T17_ceff_star_ramanujan_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:16:53.369645+00:00
-- url     : https://prove2.me/submissions/f60ae546-5e60-416a-8a45-0d68ccb96cb3

theorem solution (A d : Int) :
    (A * A) * (A + 2) + (A - 2) * (d * d)
      = A * (A * A + d * d) + 2 * (A * A - d * d) := by
  rw [Int.mul_add, Int.sub_mul, Int.mul_add, Int.mul_sub]
  have h1 : (A * A) * A = A * (A * A) := Int.mul_comm (A * A) A
  have h2 : (A * A) * 2 = 2 * (A * A) := Int.mul_comm (A * A) 2
  have h3 : A * (d * d) = A * (d * d) := rfl
  omega
