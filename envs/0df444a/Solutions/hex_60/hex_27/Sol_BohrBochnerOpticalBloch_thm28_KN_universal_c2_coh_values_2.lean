-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm28_KN_universal_c2_coh_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:43:35.555256+00:00
-- url     : https://prove2.me/submissions/e1f5f1a6-0d64-4aff-b7ac-5aa705d93e77

theorem solution :
    let num (N : Int) := N * N * N * (N + 2)
    let den (N : Int) := 4 * (N - 1) * (N + 1) * (N + 1)
    (num 2 * 9 = den 2 * 8) /\
    (num 3 * 128 = den 3 * 135) /\
    (num 4 * 25 = den 4 * 32) /\
    (num 5 * 576 = den 5 * 875) := by
  decide
