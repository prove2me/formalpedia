-- Prove2me | solution 1 for QuantumMolecularMotors.T09_quantum_emp_beats_classical_half_at_9_tenths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:14:56.839609+00:00
-- url     : https://prove2.me/submissions/d0559135-785a-45da-bdda-3ef0fd2e8e96

theorem solution :
    9 * 102 > 25 * 2 * 18 ∧ 18 > 1 := by
  exact ⟨by decide, by decide⟩
