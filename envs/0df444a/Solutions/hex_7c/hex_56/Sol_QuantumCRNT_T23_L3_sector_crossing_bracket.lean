-- Prove2me | solution 1 for QuantumCRNT.T23_L3_sector_crossing_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:39:36.869359+00:00
-- url     : https://prove2.me/submissions/ad27b3b8-466c-4bed-b3ec-838a5a137e81

theorem solution :
    (1 * 1 + 3 * 1 * 4 - 4 * 4 : Int) = -3 ∧
    (3027 * 3027 + 30000 * 3027 - 100000000 : Int) < 0 ∧
    (0 : Int) < (3028 * 3028 + 30000 * 3028 - 100000000 : Int) :=
  ⟨by omega, by omega, by omega⟩
