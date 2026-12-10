-- Prove2me | solution 1 for KloostermanWignerMagic.phase_space_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:43:03.927176+00:00
-- url     : https://prove2.me/submissions/8d523556-2368-49a6-9d3e-47701670288c

theorem solution (p : Int) :
    1 + 2 * (p - 1) + (p - 1) * (p - 1) = p * p := by
  grind
