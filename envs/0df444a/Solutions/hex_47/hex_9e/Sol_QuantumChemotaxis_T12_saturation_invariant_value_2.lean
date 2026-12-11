-- Prove2me | solution 2 for QuantumChemotaxis.T12_saturation_invariant_value
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:01:08.49893+00:00
-- url     : https://prove2.me/submissions/874cc5dd-5c2b-4c17-a2be-3c4cd59e6812

theorem solution (A d : Int) :
    2 * (A * A - d * d) * (A * A + d * d) + A * ((A * A + d * d) * (A * A + d * d)) =
    (A * A + d * d) * (A * (A * A + d * d) + 2 * (A * A - d * d)) := by
  have e1 : 2 * (A * A - d * d) * (A * A + d * d) = (A * A + d * d) * (2 * (A * A - d * d)) :=
    Int.mul_comm _ _
  have e2 : A * ((A * A + d * d) * (A * A + d * d)) = (A * A + d * d) * (A * (A * A + d * d)) := by
    rw [← Int.mul_assoc, Int.mul_comm A (A * A + d * d), Int.mul_assoc, Int.mul_comm (A * A + d * d) A]
  rw [e1, e2, ← Int.mul_add, Int.add_comm (2 * (A * A - d * d))]
