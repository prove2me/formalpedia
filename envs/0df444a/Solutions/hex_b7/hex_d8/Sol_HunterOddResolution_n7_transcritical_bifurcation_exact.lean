-- Prove2me | solution 1 for HunterOddResolution.n7_transcritical_bifurcation_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:52:22.606765+00:00
-- url     : https://prove2.me/submissions/c534cea9-c65a-4185-9fd8-e3b17a406915

theorem solution :
    let h0 : Int := 1
    let h1 : Int := 6 - 4
    let h2 : Int := 21 - 6 * 4 + 16
    let h3 : Int := 56 - 21 * 4 + 6 * 16 - 64
    let h4 : Int := 126 - 56 * 4 + 21 * 16 - 6 * 64 + 256
    let norm2 : Int := 6 + 16
    h4 = 110 ∧ norm2 = 22 ∧
    h4 * 22 = 5 * norm2^2 ∧
    norm2 * (h3 + h2 + h1 + h0) = 4 * h4 ∧
    norm2 * (h3 - 4 * h2 + 16 * h1 - 64 * h0) = 4 * h4 * (-4) ∧
    norm2 * (h2 + 2 * h1 + 3 * h0) = 4 * h4 := by
  decide
