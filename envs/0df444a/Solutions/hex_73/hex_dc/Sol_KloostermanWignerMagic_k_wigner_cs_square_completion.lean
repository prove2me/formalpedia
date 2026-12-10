-- Prove2me | solution 1 for KloostermanWignerMagic.k_wigner_cs_square_completion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:44:33.932382+00:00
-- url     : https://prove2.me/submissions/05ac2134-9ef1-4bbb-8bbe-c890b3017d60

theorem solution (d k s : Int) :
    d * (d * (d * d - k) * s * s + d * k * (1 + s) * (1 + s) - k * (d * d - k))
    = (d * d * s + k) * (d * d * s + k) - k * (d - 1) * (d * d - k) := by
  grind
