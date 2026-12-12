-- Prove2me | solution 1 for BealCycle14.irreducibility_2adic_j_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:46:30.691233+00:00
-- url     : https://prove2.me/submissions/10198a59-45eb-480f-9f1c-90eb95644810

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution :
    -- For v_2(ab) = 1: v_2(c_4) >= 6, v_2(Delta) = 4 => v_2(j) >= 14 > 0;
    -- For 4 | ab: v_2(c_4) = 5, v_2(Delta) = 4 => v_2(j) = 11 > 0;
    -- Both X_0(14)(Q) j-invariants -3^3*5^3 and 3^3*5^3*17^3 have v_2 = 0 and v_5 = 3 (vs v_5(j) = 0)!
    3 * 6 - 4 = 14 ∧ 3 * 5 - 4 = 11 ∧
    vpInt (-(3 ^ 3 * 5 ^ 3)) 2 = 0 ∧
    vpInt (3 ^ 3 * 5 ^ 3 * 17 ^ 3) 2 = 0 ∧
    vpInt (-(3 ^ 3 * 5 ^ 3)) 5 = 3 ∧
    vpInt (3 ^ 3 * 5 ^ 3 * 17 ^ 3) 5 = 3 := by
  decide
