-- Prove2me | solution 2 for QuantumGeneRegulation.T25_refractory_window_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:08:40.628247+00:00
-- url     : https://prove2.me/submissions/83aecef1-429d-4a49-ad77-337034d9fa32

theorem solution (A d : Int) :
    2 * (A * A - d * d) - A * (A * A + d * d) =
    A * A * (2 - A) - d * d * (2 + A) := by
  simp only [Int.mul_add, Int.mul_sub]
  have e1 : A * (A * A) = A * A * A := by rw [← Int.mul_assoc]
  have e2 : 2 * (A * A) = A * A * 2 := Int.mul_comm 2 (A * A)
  have e3 : A * (d * d) = d * d * A := Int.mul_comm A (d * d)
  have e4 : 2 * (d * d) = d * d * 2 := Int.mul_comm 2 (d * d)
  rw [e1, e2, e3, e4]
  omega
