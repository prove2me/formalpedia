-- Prove2me | solution 1 for Projective2DesignKyFan.cert_higher_k_four_tier_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:31:32.21127+00:00
-- url     : https://prove2.me/submissions/3943b57c-5bf2-42ad-a8ec-221b8b29c1a8

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem solution :
    -- k = 3: unsigned Hong 1/3 < C_R(3)/3 = (1+sqrt(5))/6  (i.e. 1 < (1+sqrt(5))/2 < 5/3 < (1+2*sqrt(14))/5 < sqrt(3))
    (1 < 5) ∧
    (3 * 3 * 5 < 7 * 7) ∧
    (22 * 22 < 3 * 3 * 4 * 14) ∧
    (4 * 4 * 14 < 18 * 18) ∧
    -- k = 7: unsigned Hong (5*sqrt(8)+2)/84 < C_R(7)/7 = 5/14  (i.e. 5*sqrt(8) < 28, 200 < 784)
    --        and 5/2 < (1+6*sqrt(8))/7 < (1+6*sqrt(30))/13 < sqrt(7)
    (25 * 8 < 28 * 28) ∧
    (33 * 33 < 12 * 12 * 8) ∧
    (8 * 10000 < 283 * 283 ∧ 547 * 547 < 30 * 10000 ∧ 600 + 78 * 283 < 42 * 547) ∧
    (12 * 12 * 30 < 102 * 102) ∧
    -- k = 23: unsigned Hong (21*sqrt(24)+2)/(2*23*22) < C_R(23)/23 = 14/69  (i.e. 63*sqrt(24) < 610, 95256 < 372100)
    --         and 14/3 < (1+22*sqrt(24))/23 < (1+22*sqrt(94))/45 < sqrt(23)
    (63 * 63 * 24 < 610 * 610) ∧
    (319 * 319 < 66 * 66 * 24) ∧
    (24 * 10000 < 490 * 490 ∧ 969 * 969 < 94 * 10000 ∧ 2200 + 990 * 490 < 506 * 969) ∧
    (44 * 44 * 94 < 1078 * 1078) := by
  decide
