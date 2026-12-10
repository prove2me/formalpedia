-- Prove2me | solution 1 for QuantumImmunology.T01_immune_trace_preservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:23:46.098465+00:00
-- url     : https://prove2.me/submissions/a774d562-16fb-4b9e-ba20-24f143a0ec3e

theorem solution (alpha aff tr_rho : Int) (h : tr_rho = 1) :
    alpha * aff - alpha * aff * tr_rho = 0 := by
  rw [h, Int.mul_one]
  omega
