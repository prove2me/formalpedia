-- Prove2me | solution 1 for QuantumCRNT.T17_L2_unit_budget_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:38:02.08083+00:00
-- url     : https://prove2.me/submissions/8e1cdf8a-71d0-4314-bf1f-5cdc8ceb2497

theorem solution :
    ((2 * 4 - 0) * (2 * 4 - 0) - 64 * (1 * 1) : Int) = 0 ∧
    (2 * 4 : Int) = 4 * 2 :=
  ⟨by omega, by omega⟩
