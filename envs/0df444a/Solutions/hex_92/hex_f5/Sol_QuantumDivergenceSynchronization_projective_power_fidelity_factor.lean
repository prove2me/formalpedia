-- Prove2me | solution 1 for QuantumDivergenceSynchronization.projective_power_fidelity_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:43:38.985399+00:00
-- url     : https://prove2.me/submissions/4500ab12-dcb9-46b0-8aa7-5d34323645f9

theorem solution (beta D U M N : Int) :
    M * (beta * D - 2 * U) + 2 * (N - M) * (D - U)
      = (beta * M + 2 * N - 2 * M) * D - 2 * N * U := by
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul]
  have h1 : M * (beta * D) = beta * M * D := by
    rw [← Int.mul_assoc, Int.mul_comm M beta]
  have h2 : M * (2 * U) = 2 * M * U := by
    rw [← Int.mul_assoc, Int.mul_comm M 2]
  rw [h1, h2]
  omega
