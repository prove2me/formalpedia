-- Prove2me | solution 1 for BarnardSteinerbergerSharp.regime_IV_slope_ratio_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:48:00.931074+00:00
-- url     : https://prove2.me/submissions/90b60ca5-48c3-41fd-8c0d-0f9d3b750a47

theorem solution (dN dD : Int) (hd_lo : dD ≤ 4 * dN) :
    dD - 2 * dN ≤ 2 * dN := by omega
