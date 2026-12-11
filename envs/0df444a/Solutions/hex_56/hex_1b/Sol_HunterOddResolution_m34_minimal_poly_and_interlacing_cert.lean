-- Prove2me | solution 1 for HunterOddResolution.m34_minimal_poly_and_interlacing_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:51:49.184943+00:00
-- url     : https://prove2.me/submissions/511c7427-3bab-4976-9de2-bc115b52adad

theorem solution :
    let a : Int := 892756
    let b : Int := 892757
    let d : Int := 1000000
    a^3 - 15 * a^2 * d + 63 * a * d^2 - 45 * d^3 < 0 ∧
    b^3 - 15 * b^2 * d + 63 * b * d^2 - 45 * d^3 > 0 ∧
    3 * 24 < 5 * 16 ∧
    5 * (4 * d) < a * 24 ∧
    b * 4 < 4 * d := by
  decide
