-- Prove2me | solution 2 for QuantumGeneRegulation.T19_bursting_threshold_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:07:05.846133+00:00
-- url     : https://prove2.me/submissions/0d5b4159-0a57-4728-948f-9e24c2e2bf87

theorem solution (A g d : Int) :
    (A * ((A + 2 * g) * (A + 2 * g + 2)) + (A - 2) * (d * d) < 0) ↔
    (A * ((A + 2 * g) * (A + 2 * g + 2)) < (2 - A) * (d * d)) := by
  have h1 : (A - 2) * (d * d) = -((2 - A) * (d * d)) := by
    rw [← Int.neg_mul]; congr 1; omega
  constructor <;> intro h <;> omega
