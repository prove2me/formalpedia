-- Prove2me | solution 1 for QuantumBiologicalClocks.T18_balance_line_sharp_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:16:47.059256+00:00
-- url     : https://prove2.me/submissions/8afef2bf-638e-4d86-b8cb-f6fe88dec52a

theorem solution (p q : Int) (_hq : 0 < q) :
    (4 * (q + p) > 2 * (q + 3 * p) ↔ p < q) ∧
    (4 * (q + p) < 2 * (q + 3 * p) ↔ p > q) := by
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
