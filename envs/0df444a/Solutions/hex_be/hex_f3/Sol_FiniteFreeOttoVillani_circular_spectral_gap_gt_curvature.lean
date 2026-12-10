-- Prove2me | solution 1 for FiniteFreeOttoVillani.circular_spectral_gap_gt_curvature
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:01:46.224217+00:00
-- url     : https://prove2.me/submissions/a912d597-79e3-4d13-8071-acade02cd29d

theorem solution (d : Int) (hd : 3 ≤ d) :
    d < 2 * (d - 1) ∧ 4 * (d - 1) = 2 * (2 * d) - 4 :=
  ⟨by omega, by omega⟩
