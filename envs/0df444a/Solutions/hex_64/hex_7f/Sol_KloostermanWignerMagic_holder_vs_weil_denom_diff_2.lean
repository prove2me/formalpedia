-- Prove2me | solution 2 for KloostermanWignerMagic.holder_vs_weil_denom_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:44:05.302958+00:00
-- url     : https://prove2.me/submissions/4fef2a99-f9fc-4082-a71f-af0b64d61679

theorem solution (p : Int) :
    (4 * p * p * p - 6 * p * p - 6 * p - 2) - 4 * p * (p * p - 2 * p - 1)
    = 2 * (p * p - p - 1) := by
  grind
