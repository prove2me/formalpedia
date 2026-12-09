-- Prove2me | solution 1 for SignedSimplicialBrouwer.intersecting_cs_square_completion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:56:16.748132+00:00
-- url     : https://prove2.me/submissions/9c3ab167-3e3c-4342-bf47-b2fb165174e3

theorem solution (m r k s : Int) :
    (m - k) * s * s + k * (m * (r + 1) - s) * (m * (r + 1) - s)
      - k * (m - k) * (m * (r + 1) * (r + 1) + m * (m - 1))
    = m * ((s - k * (r + 1)) * (s - k * (r + 1)) - k * (m - k) * (m - 1)) := by
  grind
