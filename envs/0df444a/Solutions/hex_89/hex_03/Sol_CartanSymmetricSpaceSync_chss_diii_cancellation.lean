-- Prove2me | solution 1 for CartanSymmetricSpaceSync.chss_diii_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:37:18.556703+00:00
-- url     : https://prove2.me/submissions/889174c9-89dd-446f-abfe-daf140914933

theorem solution (S Q P : Int) (hP : 2 * P = S * S - Q) :
    16 * (S * S) - 8 * S + 8 * (S - Q) = 8 * Q + 32 * P := by
  omega
