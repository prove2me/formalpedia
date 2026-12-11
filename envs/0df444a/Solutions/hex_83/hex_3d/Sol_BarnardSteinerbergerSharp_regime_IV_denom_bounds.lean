-- Prove2me | solution 1 for BarnardSteinerbergerSharp.regime_IV_denom_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:47:49.602741+00:00
-- url     : https://prove2.me/submissions/75177688-abae-40c7-8c8d-8d33ea3b7d98

theorem solution (dN dD : Int)
    (hd_lo : dD ≤ 4 * dN) (hd_hi : 3 * dN ≤ dD) :
    4 * (dD - 2 * dN) ≤ 2 * dD ∧ 3 * dN ≤ dD := by
  constructor <;> omega
