-- Prove2me | solution 2 for QuantumChemotaxis.T11_saturation_invariant_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:00:52.011742+00:00
-- url     : https://prove2.me/submissions/c8ce2272-ce43-4e62-9151-742acc50698d

theorem solution (A d : Int) :
    (A * A + d * d) * (A * A + d * d) * (2 * (A * A - d * d)) -
    2 * ((A * A + d * d) * (A * A + d * d)) * (A * A - d * d) = 0 := by
  have h1 : (A * A + d * d) * (A * A + d * d) * (2 * (A * A - d * d)) =
            2 * ((A * A + d * d) * (A * A + d * d)) * (A * A - d * d) := by
    rw [← Int.mul_assoc, Int.mul_comm ((A * A + d * d) * (A * A + d * d)) 2]
  omega
