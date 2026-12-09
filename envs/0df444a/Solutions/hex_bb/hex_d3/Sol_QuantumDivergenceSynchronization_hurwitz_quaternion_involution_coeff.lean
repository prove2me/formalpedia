-- Prove2me | solution 1 for QuantumDivergenceSynchronization.hurwitz_quaternion_involution_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:42:53.943147+00:00
-- url     : https://prove2.me/submissions/e3ac2cf5-29d4-46f7-ae31-bb8b0a574dd9

theorem solution (q0 q1 q2 q3 : Int) :
    (q0 + (-q0) + (-q0) + (-q0) = -2 * q0) ∧
    (q1 + (-q1) + q1 + q1 = 2 * q1) ∧
    (q2 + q2 + (-q2) + q2 = 2 * q2) ∧
    (q3 + q3 + q3 + (-q3) = 2 * q3) :=
  ⟨by omega, by omega, by omega, by omega⟩
