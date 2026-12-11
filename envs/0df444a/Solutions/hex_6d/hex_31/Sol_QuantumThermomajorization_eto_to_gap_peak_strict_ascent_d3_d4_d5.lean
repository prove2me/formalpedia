-- Prove2me | solution 1 for QuantumThermomajorization.eto_to_gap_peak_strict_ascent_d3_d4_d5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:28:11.47196+00:00
-- url     : https://prove2.me/submissions/5e8c3ba3-990f-4b6a-ae38-f9ed67c81724

theorem solution :
    -- d = 3 peak: 2*(1/2)^2 = 1/2
    -- d = 4 peak: 2*(2/3)^3 = 16/27
    -- d = 5 peak: 2*(3/4)^4 = 81/128
    (2 * 1 * 27 < 16 * 4) ∧
    (16 * 128 < 81 * 27) ∧
    (2 * (2 * 2 * 2) = 16) ∧
    (2 * (3 * 3 * 3 * 3) = 162) ∧
    (2 * 81 = 162) := by
  omega
