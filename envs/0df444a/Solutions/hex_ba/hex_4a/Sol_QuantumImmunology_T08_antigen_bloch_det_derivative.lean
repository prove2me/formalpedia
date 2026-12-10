-- Prove2me | solution 1 for QuantumImmunology.T08_antigen_bloch_det_derivative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:25:31.439614+00:00
-- url     : https://prove2.me/submissions/3abce54f-7e7a-4b7e-8622-f0b40df6a02b

theorem solution (beta s2 dot : Int) :
    -(2 * (-(beta * (dot - dot * s2)))) = beta * dot * (1 - s2) * 2 := by
  have h1 : dot - dot * s2 = dot * (1 - s2) := by rw [Int.mul_sub, Int.mul_one]
  rw [h1, Int.mul_neg, Int.neg_neg, Int.mul_comm 2, Int.mul_assoc beta dot (1 - s2)]
