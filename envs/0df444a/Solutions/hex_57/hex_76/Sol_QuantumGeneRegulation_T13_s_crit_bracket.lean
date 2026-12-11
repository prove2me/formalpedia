-- Prove2me | solution 1 for QuantumGeneRegulation.T13_s_crit_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:05:46.208702+00:00
-- url     : https://prove2.me/submissions/7702d998-e01f-4964-af72-d0ce28bbcf9b

theorem solution :
    ((2 * 2095 * 2095 * 2095 * 2095 - 12 * 2095 * 2095 * 2095 * 1000 +
      19 * 2095 * 2095 * 1000000 - 6 * 2095 * 1000000000 + 1000000000000 : Int) > 0) ∧
    ((2 * 2096 * 2096 * 2096 * 2096 - 12 * 2096 * 2096 * 2096 * 1000 +
      19 * 2096 * 2096 * 1000000 - 6 * 2096 * 1000000000 + 1000000000000 : Int) < 0) := by
  decide
