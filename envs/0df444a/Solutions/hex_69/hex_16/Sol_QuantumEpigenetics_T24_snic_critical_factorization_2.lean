-- Prove2me | solution 2 for QuantumEpigenetics.T24_snic_critical_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:05:04.561431+00:00
-- url     : https://prove2.me/submissions/d7edf929-52e4-4c25-a3b8-1c7c59ca04de

theorem solution (w u v : Int) (hunit : u * u + v * v = 1) :
    -w * (1 + 2 * (u * v)) = -w * ((u + v) * (u + v)) := by
  have hsq : (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
    omega
  rw [hsq, ← hunit]
  have : u * u + v * v + 2 * (u * v) = u * u + 2 * (u * v) + v * v := by omega
  rw [this]
