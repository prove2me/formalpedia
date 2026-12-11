-- Prove2me | solution 1 for QuantumGeneRegulation.T08_resonant_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:04:36.490282+00:00
-- url     : https://prove2.me/submissions/210e18b8-3aa0-4419-aca1-f5878e17d54b

theorem solution (g y : Int) :
    (1 + g) * ((1 + 2 * g) * (1 + 2 * g)) + (1 + 2 * g) * y =
    (1 + 2 * g) * ((1 + g) * (1 + 2 * g) + y) := by
  have e1 : (1 + g) * ((1 + 2 * g) * (1 + 2 * g)) = (1 + 2 * g) * ((1 + g) * (1 + 2 * g)) := by
    rw [← Int.mul_assoc, Int.mul_comm (1 + g) (1 + 2 * g), Int.mul_assoc, Int.mul_comm (1 + 2 * g) (1 + g)]
  rw [e1, ← Int.mul_add]
