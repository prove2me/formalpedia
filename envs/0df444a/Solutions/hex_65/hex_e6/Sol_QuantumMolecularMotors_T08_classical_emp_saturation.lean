-- Prove2me | solution 1 for QuantumMolecularMotors.T08_classical_emp_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:14:40.439481+00:00
-- url     : https://prove2.me/submissions/3b6301dd-99fa-4158-b4e4-b2ef32cb4645

theorem solution (e : Int) :
    4 * e * (2 * e - e) = (2 * e) * (2 * e) := by
  have h1 : 2 * e - e = e := by omega
  have h2 : (2 * e) * (2 * e) = 4 * (e * e) := by
    rw [Int.mul_assoc, Int.mul_left_comm e 2 e, ← Int.mul_assoc]; rfl
  rw [h1, Int.mul_assoc 4 e e, h2]
