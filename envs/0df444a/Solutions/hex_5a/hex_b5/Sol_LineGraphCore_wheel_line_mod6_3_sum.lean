-- Prove2me | solution 1 for LineGraphCore.wheel_line_mod6_3_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:55:13.880671+00:00
-- url     : https://prove2.me/submissions/7f246198-38d3-40f8-8d7a-6839bcc0a53b

theorem solution (r : Nat) :
    (6 * r + 2) + (6 * r + 1) + 1 + 2 = 2 * (6 * r + 3) := by
  omega
