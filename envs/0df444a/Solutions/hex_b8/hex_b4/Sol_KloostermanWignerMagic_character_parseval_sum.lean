-- Prove2me | solution 1 for KloostermanWignerMagic.character_parseval_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:42:35.557181+00:00
-- url     : https://prove2.me/submissions/c00bc23a-1198-469f-aaf1-225e19179cf4

theorem solution (p : Int) :
    p * (p - 1) - (p - 1) - 2 = p * p - 2 * p - 1 := by
  grind
