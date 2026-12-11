-- Prove2me | solution 1 for QuantumThermomajorization.eto_to_gap_d3_identity_and_continuity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:27:43.725433+00:00
-- url     : https://prove2.me/submissions/151609a1-cf8b-417e-b03f-a0ecd682f271

theorem solution (g1 g2 g3 Z : Int)
    (hsum : g1 + g2 + g3 = Z) :
    (g1 - g2) * (g1 - g3) - g1 * (2 * g1 - Z) = g2 * g3 ∧
    (2 * g1 = Z → (g1 - g2) * (g1 - g3) = g2 * g3) := by
  refine ⟨by grind, fun h => by grind⟩
