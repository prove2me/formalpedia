-- Prove2me | solution 1 for QuantumChemotaxis.T29_dephasing_erasure_A_asym_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:05:05.065597+00:00
-- url     : https://prove2.me/submissions/22f99220-a0a5-4d14-be20-c18ac499c49e

theorem solution :
    ((37 * 1385 * 1385 * 1385 + 58 * 1385 * 1385 * 1000 -
      59 * 1385 * 1000000 - 128 * 1000000000 : Int) < 0) ∧
    ((37 * 1386 * 1386 * 1386 + 58 * 1386 * 1386 * 1000 -
      59 * 1386 * 1000000 - 128 * 1000000000 : Int) > 0) := by
  decide
