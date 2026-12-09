-- Prove2me | solution 1 for QuantumDivergenceSynchronization.rp_bures_strict_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:44:18.726675+00:00
-- url     : https://prove2.me/submissions/30f41d67-75c4-4a70-8cc4-c82b44b7d5ae

theorem solution (D U : Int) (hU : 0 < U) :
    (1 * 2 + 2 * 1 - 2 * 2) * D - 2 * 1 * U = -(2 * U) ∧
    (1 * 2 + 2 * 1 - 2 * 2) * D - 2 * 1 * U < 0 := by
  have hid : (1 * 2 + 2 * 1 - 2 * 2) * D - 2 * 1 * U = -(2 * U) := by omega
  exact ⟨hid, by omega⟩
