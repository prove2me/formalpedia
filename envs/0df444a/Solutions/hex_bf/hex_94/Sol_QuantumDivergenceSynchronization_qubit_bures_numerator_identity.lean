-- Prove2me | solution 1 for QuantumDivergenceSynchronization.qubit_bures_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:44:58.889244+00:00
-- url     : https://prove2.me/submissions/d6f8b456-568d-4031-b35a-41bd2e67137d

theorem solution (p q a b : Int) :
    2 * (2 * (q * q) * b - (p * p) * b) - (p * p) * b + (p * p) * a
      = 4 * (q * q) * b - (p * p) * (3 * b - a) := by
  simp only [Int.mul_sub]
  have h1 : 2 * (2 * (q * q) * b) = 4 * (q * q) * b := by
    rw [Int.mul_assoc 2 (q * q) b, ← Int.mul_assoc 2 2 ((q * q) * b), Int.mul_assoc 4 (q * q) b]
    rfl
  have h2 : (p * p) * (3 * b) = 3 * ((p * p) * b) := by
    rw [← Int.mul_assoc, Int.mul_comm (p * p) 3, Int.mul_assoc]
  rw [h1, h2]
  omega
