-- Prove2me | solution 1 for BarnardSteinerbergerSharp.integral_eq_zero_residual
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:49:30.461842+00:00
-- url     : https://prove2.me/submissions/277fa4ad-1f5f-4021-a2d8-02f47698697d

theorem solution (s2_sin cos_phi : Int) :
    s2_sin + (cos_phi - s2_sin) + (1 - cos_phi) - 1 = 0 := by omega
