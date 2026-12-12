-- Prove2me | solution 1 for BealCycle13.e864_curve_invariants_and_j_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:42:48.325265+00:00
-- url     : https://prove2.me/submissions/ad2b7155-07cc-4334-8ab4-e472c8f8712e

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution :
    -- E_{864}: Y^2 = X^3 + 3X + 2  => c4 = -144, Delta = -3456, j = +864
    -- 864a1:   Y^2 = X^3 - 3X + 6  => c4 = 144,  Delta = -13824, j = -216
    -- 864b1:   Y^2 = X^3 - 24X + 48 => c4 = 1152, Delta = -110592, j = -13824
    -- 864c1:   Y^2 = X^3 + 24X - 16 => c4 = -1152, Delta = -995328, j = +1536
    (-48 * 3 : Int) ^ 3 = 864 * (-16 * (4 * 3 ^ 3 + 27 * 2 ^ 2)) ∧
    (-48 * (-3) : Int) ^ 3 = (-216) * (-16 * (4 * (-3) ^ 3 + 27 * 6 ^ 2)) ∧
    (-48 * (-24) : Int) ^ 3 = (-13824) * (-16 * (4 * (-24) ^ 3 + 27 * 48 ^ 2)) ∧
    (-48 * 24 : Int) ^ 3 = 1536 * (-16 * (4 * 24 ^ 3 + 27 * (-16) ^ 2)) ∧
    (864 : Int) ≠ -216 ∧ (864 : Int) ≠ -13824 ∧ (864 : Int) ≠ 1536 := by
  decide
