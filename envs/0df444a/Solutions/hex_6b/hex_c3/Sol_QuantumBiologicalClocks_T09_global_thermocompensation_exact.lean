-- Prove2me | solution 1 for QuantumBiologicalClocks.T09_global_thermocompensation_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:14:27.614885+00:00
-- url     : https://prove2.me/submissions/061632fd-dd10-45e4-a6fe-08d53009ffc2

theorem solution (Om S1 S2 : Int) :
    64 * Om * Om - (S1 - S1) * (S1 - S1) = 64 * Om * Om - (S2 - S2) * (S2 - S2) := by
  simp
