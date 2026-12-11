-- Prove2me | solution 1 for BarnardSteinerbergerSharp.region_III_oscillation_cancels
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:48:45.770703+00:00
-- url     : https://prove2.me/submissions/bbd720e3-a067-410b-b647-52de2a13d8c6

theorem solution (half_d osc two_c2_d : Int) :
    (half_d + osc) + (two_c2_d + half_d - osc) = 2 * half_d + two_c2_d := by omega
