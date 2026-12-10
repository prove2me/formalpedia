-- Prove2me | solution 1 for QuantumImmunology.T07_immune_bloch_det_derivative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:25:14.882561+00:00
-- url     : https://prove2.me/submissions/011ffd43-3fcf-4689-8c37-bade8086193c

theorem solution (alpha r2 dot : Int) :
    -(2 * (alpha * (dot - dot * r2))) = -(alpha * dot * (1 - r2) * 2) := by
  have h1 : dot - dot * r2 = dot * (1 - r2) := by rw [Int.mul_sub, Int.mul_one]
  rw [h1, Int.mul_comm 2, Int.mul_assoc alpha dot (1 - r2)]
