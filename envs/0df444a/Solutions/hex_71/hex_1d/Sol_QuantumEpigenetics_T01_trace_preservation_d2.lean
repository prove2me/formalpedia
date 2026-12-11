-- Prove2me | solution 1 for QuantumEpigenetics.T01_trace_preservation_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:58:59.524241+00:00
-- url     : https://prove2.me/submissions/296df51a-ec16-4bff-b117-823447d4c7cc

theorem solution (p1 p2 : Int) (hsum : p1 + p2 = 1) :
    let tr2 := p1 * p1 + p2 * p2
    (p1 * p1 - tr2 * p1) + (p2 * p2 - tr2 * p2) = 0 := by
  dsimp only
  have h1 : (p1 * p1 - (p1 * p1 + p2 * p2) * p1) + (p2 * p2 - (p1 * p1 + p2 * p2) * p2)
      = (p1 * p1 + p2 * p2) * (1 - (p1 + p2)) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_one]
    omega
  rw [h1, hsum]
  omega
