-- Prove2me | solution 1 for UnitaryCayleySNFCore.t16_det_2pow_val
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:01:00.086419+00:00
-- url     : https://prove2.me/submissions/8c69b4e7-0478-4e4e-9fc4-2857d87c2b00

theorem solution (q : Nat) (hq : q >= 4) :
    2 * (q - 1) + 2 = 2 * q := by omega
