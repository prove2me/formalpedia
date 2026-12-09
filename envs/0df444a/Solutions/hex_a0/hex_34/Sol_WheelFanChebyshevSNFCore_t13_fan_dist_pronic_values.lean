-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t13_fan_dist_pronic_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:31:05.38096+00:00
-- url     : https://prove2.me/submissions/8ee5fddb-1bfa-48e0-9467-04d52cf0e048

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution :
    (4 / 2) * (4 / 2 + 1) = 6 ∧
    (6 / 2) * (6 / 2 + 1) = 12 ∧
    (8 / 2) * (8 / 2 + 1) = 20 ∧
    (10 / 2) * (10 / 2 + 1) = 30 ∧
    (12 / 2) * (12 / 2 + 1) = 42 := by decide
