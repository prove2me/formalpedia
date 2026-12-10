-- Prove2me | solution 1 for KloostermanWignerMagic.sidon_fourth_moment_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:46:27.218736+00:00
-- url     : https://prove2.me/submissions/b9f14470-2c74-45ef-b9b0-c6585196a469

theorem solution (s : Int) :
    s * s + s * (s - 1) = s * (2 * s - 1) := by
  grind
